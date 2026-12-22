import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# Recovering order statistics from count moments on a finite grid

A finite law is a mixture of strictly increasing rows of real observations.
For each threshold t, ν₁(t) and ν₂(t) are the first two raw moments of the count.
Grid.threshold_iff gives the least number of curves for a given finite grid.
Grid.hidden_cut and Grid.gap_bound describe the sharp ambiguity at a cut.
The expressions P.jump 1 y and P.jump 2 y give Δν₁(y) and Δν₂(y).
Rank indices here start at zero. The observation in column k has rank k.val + 1.
The accompanying note and Lean source were developed with substantial assistance
from OpenAI's ChatGPT environment.
-/

noncomputable section Original
namespace RankRecovery
open Finset
variable {Ω : Type*} [Fintype Ω] {n : ℕ}

structure Law (Ω : Type*) [Fintype Ω] (n : ℕ) where
  x : Ω → Fin n → ℝ
  w : Ω → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  sorted : ∀ i, StrictMono (x i)

namespace Law
variable (P : Law Ω n)

/-- Across different rows a shared value must have the same rank. -/
def Separate : Prop := ∀ i j k l, P.x i k = P.x j l → k = l

def count (i : Ω) (t : ℝ) := #{k | P.x i k ≤ t}
def before (i : Ω) (t : ℝ) := #{k | P.x i k < t}
/-- Raw moment of order p of the count at threshold t. -/
def moment (p : ℕ) (t : ℝ) : ℝ := ∑ i, P.w i * (P.count i t : ℝ)^p

/-- ν₁(t) is the mean count at threshold t. -/
abbrev ν₁ : ℝ → ℝ := P.moment 1

/-- ν₂(t) is the second raw moment of the count at threshold t. -/
abbrev ν₂ : ℝ → ℝ := P.moment 2

def prior (p : ℕ) (t : ℝ) : ℝ := ∑ i, P.w i * (P.before i t : ℝ)^p
def jump (p : ℕ) (y : ℝ) := P.moment p y - P.prior p y
def atom (k : Fin n) (y : ℝ) : ℝ := ∑ i, if P.x i k = y then P.w i else 0
def cdf (k : Fin n) (t : ℝ) : ℝ := ∑ i, if P.x i k ≤ t then P.w i else 0
def support : Finset ℝ := univ.image (fun a : Ω × Fin n => P.x a.1 a.2)

theorem mem_support (i : Ω) (k : Fin n) : P.x i k ∈ P.support :=
  mem_image.mpr ⟨(i,k), mem_univ _, rfl⟩

theorem isolated_implies_separate
    (h : Function.Injective (fun a : Ω × Fin n => P.x a.1 a.2)) : P.Separate := by
  intro i j k l he
  exact congrArg Prod.snd (h (a₁ := (i,k)) (a₂ := (j,l)) he)

theorem counts_at (i : Ω) (k : Fin n) :
    P.count i (P.x i k) = k.val + 1 ∧ P.before i (P.x i k) = k.val := by
  have a : (univ.filter fun j => P.x i j ≤ P.x i k) = (Iic k : Finset (Fin n)) := by
    ext j
    simp [(P.sorted i).le_iff_le]
  have b : (univ.filter fun j => P.x i j < P.x i k) = (Iio k : Finset (Fin n)) := by
    ext j
    simp [(P.sorted i).lt_iff_lt]
  simp [count, before, a, b]

theorem unchanged (i : Ω) (y : ℝ) (h : ∀ k, P.x i k ≠ y) :
    P.count i y = P.before i y := by
  unfold count before
  congr 1
  ext k
  simp [lt_iff_le_and_ne, h k]

/-- An atom is positive precisely at an observed value of this rank. -/
theorem atom_pos (i : Ω) (k : Fin n) : 0 < P.atom k (P.x i k) := by
  apply sum_pos'
  · intro j _
    split
    · exact (P.pos j).le
    · exact le_rfl
  · exact ⟨i, mem_univ _, by simpa using P.pos i⟩

def slope (k : Fin n) : ℝ := 2 * (k.val : ℝ) + 1

theorem slope_injective : Function.Injective (@slope n) := by
  intro k l he
  unfold slope at he
  apply Fin.ext
  exact_mod_cast (show (k.val : ℝ) = l.val by linarith)

theorem jump_eq (p : ℕ) (y : ℝ) :
    P.jump p y = ∑ i, P.w i * ((P.count i y : ℝ)^p - (P.before i y : ℝ)^p) := by
  simp only [jump, moment, prior, mul_sub, sum_sub_distrib]

/-- The measured jumps and the total mass entering a single rank. -/
theorem jumps_at (h : P.Separate) (i : Ω) (k : Fin n) :
    P.jump 1 (P.x i k) = P.atom k (P.x i k) ∧
    P.jump 2 (P.x i k) = slope k * P.atom k (P.x i k) := by
  rw [P.jump_eq, P.jump_eq, atom, mul_sum]
  constructor <;> apply sum_congr rfl <;> intro j _
  · by_cases he : P.x j k = P.x i k
    · rw [← he, if_pos rfl, (P.counts_at j k).1, (P.counts_at j k).2]
      push_cast
      ring
    · have ha : ∀ l, P.x j l ≠ P.x i k := by
        intro l hl
        exact he ((h j i l k hl) ▸ hl)
      rw [if_neg he, P.unchanged j _ ha, sub_self, mul_zero]
  · by_cases he : P.x j k = P.x i k
    · rw [← he, if_pos rfl, (P.counts_at j k).1, (P.counts_at j k).2]
      unfold slope
      push_cast
      ring
    · have ha : ∀ l, P.x j l ≠ P.x i k := by
        intro l hl
        exact he ((h j i l k hl) ▸ hl)
      rw [if_neg he, P.unchanged j _ ha, sub_self, mul_zero, mul_zero]

theorem recover_rank (h : P.Separate) (i : Ω) (k : Fin n) :
    (1 + P.jump 2 (P.x i k) / P.jump 1 (P.x i k)) / 2 = (k.val : ℝ) + 1 := by
  rw [(P.jumps_at h i k).1, (P.jumps_at h i k).2,
    mul_div_cancel_right₀ _ (P.atom_pos i k).ne']
  unfold slope
  ring

def decode (k : Fin n) (a b : ℝ) := if b = slope k * a then a else 0

theorem decode_at (h : P.Separate) (k : Fin n) (y : ℝ) :
    decode k (P.jump 1 y) (P.jump 2 y) = P.atom k y := by
  by_cases hy : y ∈ P.support
  · obtain ⟨⟨i,l⟩, _, rfl⟩ := mem_image.mp hy
    change decode k (P.jump 1 (P.x i l)) (P.jump 2 (P.x i l)) = P.atom k (P.x i l)
    rw [decode, (P.jumps_at h i l).1, (P.jumps_at h i l).2]
    by_cases hl : l = k
    · subst l
      rw [if_pos rfl]
    · rw [if_neg (fun e => hl (slope_injective (mul_right_cancel₀ (P.atom_pos i l).ne' e)))]
      symm
      exact sum_eq_zero fun j _ => if_neg (fun e => hl (h j i k l e).symm)
  · have hn : ∀ i k, P.x i k ≠ y := by
      intro i l he
      exact hy (he ▸ P.mem_support i l)
    have hz : P.jump 1 y = 0 := by
      rw [P.jump_eq]
      exact sum_eq_zero fun i _ => by rw [P.unchanged i y (hn i), sub_self, mul_zero]
    rw [hz]
    have ha : P.atom k y = 0 := sum_eq_zero fun i _ => if_neg (hn i k)
    simp [ha, decode]

/-- Any finite grid covering the support works. Extra points contribute zero. -/
theorem reconstruct (h : P.Separate) (k : Fin n) (t : ℝ)
    (S : Finset ℝ) (hs : P.support ⊆ S) :
    (∑ y ∈ S with y ≤ t, decode k (P.jump 1 y) (P.jump 2 y)) = P.cdf k t := by
  simp_rw [P.decode_at h k, atom]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]
  simp [mem_filter, hs (P.mem_support i k)]

/-- A common point just to the left works simultaneously for the whole grid. -/
theorem left_grid (S : Finset ℝ) (y : ℝ) :
    ∃ z : ℝ, z < y ∧ ∀ x ∈ S, (x ≤ z ↔ x < y) := by
  let T := insert (y-1) (S.filter fun x => x < y)
  have ht : T.Nonempty := ⟨y-1, mem_insert_self _ _⟩
  have hlt : T.max' ht < y := by
    rcases mem_insert.mp (max'_mem T ht) with he|he
    · linarith
    · exact (mem_filter.mp he).2
  exact ⟨_, hlt, fun x hx => ⟨fun h => h.trans_lt hlt, fun h =>
    le_max' T x (mem_insert_of_mem (mem_filter.mpr ⟨hx,h⟩))⟩⟩

theorem prior_eq (p : ℕ) (y z : ℝ) (hg : ∀ x ∈ P.support, (x ≤ z ↔ x < y)) :
    P.prior p y = P.moment p z := by
  apply sum_congr rfl
  intro i _
  have h : P.before i y = P.count i z := by
    unfold before count
    congr 1
    ext k
    simp [hg _ (P.mem_support i k)]
  rw [h]

/-- The two moment curves alone identify all rank CDFs, even for different state spaces. -/
theorem identifiable {Λ : Type*} [Fintype Λ] (Q : Law Λ n)
    (hp : P.Separate) (hq : Q.Separate)
    (h₁ : P.ν₁ = Q.ν₁) (h₂ : P.ν₂ = Q.ν₂) :
    ∀ k, P.cdf k = Q.cdf k := by
  let S := P.support ∪ Q.support
  have hs : P.support ⊆ S := subset_union_left
  have ht : Q.support ⊆ S := subset_union_right
  intro k
  funext t
  rw [← P.reconstruct hp k t S hs, ← Q.reconstruct hq k t S ht]
  apply sum_congr rfl
  intro y _
  obtain ⟨z, _, hz⟩ := left_grid S y
  have eq (p : ℕ) (he : P.moment p = Q.moment p) : P.jump p y = Q.jump p y := by
    rw [jump, jump, P.prior_eq p y z (fun x hx => hz x (hs hx)),
      Q.prior_eq p y z (fun x hx => hz x (ht hx)), he]
  rw [eq 1 h₁, eq 2 h₂]

/-- Exact recovery by this pointwise test characterizes rank separation. -/
theorem exact_iff :
    (∀ k y, decode k (P.jump 1 y) (P.jump 2 y) = P.atom k y) ↔ P.Separate := by
  refine ⟨?_, fun h => P.decode_at h⟩
  intro he i j k l hij
  have good (a : Ω) (r : Fin n) :
      P.jump 2 (P.x a r) = slope r * P.jump 1 (P.x a r) ∧ 0 < P.jump 1 (P.x a r) := by
    have hu := P.atom_pos a r
    rw [← he] at hu
    unfold decode at hu
    split at hu
    · exact ⟨by assumption, hu⟩
    · exact False.elim (lt_irrefl _ hu)
  have u := good i k
  rw [hij] at u
  exact slope_injective (mul_right_cancel₀ u.2.ne' (u.1.symm.trans (good j l).1))

theorem count_event (i : Ω) (k : Fin n) (t : ℝ) :
    P.x i k ≤ t ↔ k.val + 1 ≤ P.count i t := by
  constructor
  · intro h
    rw [← (P.counts_at i k).1]
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans h⟩
  · intro h
    by_contra hn
    have hu : P.count i t ≤ P.before i (P.x i k) := by
      apply card_le_card
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (mem_filter.mp hj).2 (lt_of_not_ge hn)⟩
    rw [(P.counts_at i k).2] at hu
    omega

/-- Each observation in the pooled support gives a positive first jump. -/
theorem observable_support (y : ℝ) :
    y ∈ P.support ↔ 0 < P.jump 1 y := by
  constructor
  · intro hy
    obtain ⟨⟨i,k⟩, _, rfl⟩ := mem_image.mp hy
    change 0 < P.jump 1 (P.x i k)
    rw [P.jump_eq]
    apply sum_pos'
    · intro j _
      have h : P.before j (P.x i k) ≤ P.count j (P.x i k) := by
        apply card_le_card
        intro l hl
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.le⟩
      simp only [pow_one]
      exact mul_nonneg (P.pos j).le (sub_nonneg.mpr (Nat.cast_le.mpr h))
    · refine ⟨i, mem_univ i, ?_⟩
      rw [(P.counts_at i k).1, (P.counts_at i k).2]
      simp [P.pos i]
  · intro hp
    by_contra hn
    have he (i : Ω) : P.count i y = P.before i y :=
      P.unchanged i y fun k e => hn (e ▸ P.mem_support i k)
    simp only [jump, moment, prior, he, sub_self, lt_self_iff_false] at hp

/-- A score obtained from the two jump functions and a proposed label at each value. -/
def score (S : Finset ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ y ∈ S, (2 * f y * P.jump 2 y - f y ^ 2 * P.jump 1 y)

def errorSum (f : ℝ → ℝ) : ℝ :=
  ∑ i, P.w i * ∑ k, (slope k - f (P.x i k))^2

private theorem score_row (i : Ω) (S : Finset ℝ) (hs : P.support ⊆ S) (f : ℝ → ℝ) :
    (∑ y ∈ S, (2 * f y * (P.w i * ((P.count i y : ℝ)^2 - (P.before i y : ℝ)^2)) -
      f y ^ 2 * (P.w i * ((P.count i y : ℝ)^1 - (P.before i y : ℝ)^1)))) =
    P.w i * (∑ k : Fin n, slope k ^ 2) -
      P.w i * ∑ k, (slope k - f (P.x i k))^2 := by
  have sub : univ.image (P.x i) ⊆ S := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hy
    exact hs (P.mem_support i k)
  rw [← sum_subset sub]
  · rw [sum_image (P.sorted i).injective.injOn, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [(P.counts_at i k).1, (P.counts_at i k).2]
    unfold slope
    push_cast
    ring
  · intro y _ hn
    have hu : ∀ k, P.x i k ≠ y := fun k e => hn (mem_image.mpr ⟨k, mem_univ _, e⟩)
    simp [P.unchanged i y hu]

theorem score_identity (S : Finset ℝ) (hs : P.support ⊆ S) (f : ℝ → ℝ) :
    P.score S f = (∑ k : Fin n, slope k ^ 2) - P.errorSum f := by
  unfold score errorSum
  simp only [jump_eq, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  have h := fun i => P.score_row i S hs f
  simp_rw [h]
  rw [sum_sub_distrib, ← sum_mul, P.total, one_mul]
  simp only [mul_sum]

theorem error_zero (f : ℝ → ℝ) :
    P.errorSum f = 0 ↔ ∀ i k, slope k = f (P.x i k) := by
  unfold errorSum
  have h (i : Ω) : 0 ≤ ∑ k, (slope k - f (P.x i k))^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (P.pos i).le (h i))]
  constructor
  · intro he i k
    have hi := (mul_eq_zero.mp (he i (mem_univ i))).resolve_left (P.pos i).ne'
    have hzero := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun l => (slope l - f (P.x i l))^2) (fun _ _ => sq_nonneg _)).mp hi k (mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · intro he i _
    simp [he i]

/-- Observable sum of squared second jumps divided by first jumps.
The value at a zero denominator is zero by Lean's division convention. -/
def energy (S : Finset ℝ) : ℝ := ∑ y ∈ S, P.jump 2 y ^ 2 / P.jump 1 y

theorem energy_gap (S : Finset ℝ) (hs : P.support ⊆ S) :
    (∑ k : Fin n, slope k ^ 2) - P.energy S =
      P.errorSum (fun y => P.jump 2 y / P.jump 1 y) := by
  have he : P.energy S = P.score S (fun y => P.jump 2 y / P.jump 1 y) := by
    apply sum_congr rfl
    intro y _
    by_cases h : P.jump 1 y = 0
    · simp [h]
    · field_simp
      ring
  rw [he, P.score_identity S hs]
  ring

theorem energy_le (S : Finset ℝ) (hs : P.support ⊆ S) :
    P.energy S ≤ ∑ k : Fin n, slope k ^ 2 := by
  rw [← sub_nonneg, P.energy_gap S hs]
  exact sum_nonneg fun i _ => mul_nonneg (P.pos i).le (sum_nonneg fun _ _ => sq_nonneg _)

/-- Rank separation can be certified directly from the two observed curves. -/
theorem certificate (S : Finset ℝ) (hs : P.support ⊆ S) :
    P.energy S = (∑ k : Fin n, slope k ^ 2) ↔ P.Separate := by
  rw [eq_comm, ← sub_eq_zero, P.energy_gap S hs, P.error_zero]
  constructor
  · intro he i j k l hij
    apply slope_injective
    rw [he i k, he j l, hij]
  · intro h i k
    rw [(P.jumps_at h i k).1, (P.jumps_at h i k).2,
      mul_div_cancel_right₀ _ (P.atom_pos i k).ne']

/-- Only one law needs a separation hypothesis. -/
theorem identified {Λ : Type*} [Fintype Λ] (Q : Law Λ n)
    (hp : P.Separate) (h₁ : P.ν₁ = Q.ν₁) (h₂ : P.ν₂ = Q.ν₂) :
    Q.Separate ∧ ∀ k, P.cdf k = Q.cdf k := by
  let S := P.support ∪ Q.support
  have hs : P.support ⊆ S := subset_union_left
  have ht : Q.support ⊆ S := subset_union_right
  have eq (p : ℕ) (he : P.moment p = Q.moment p) (y : ℝ) : P.jump p y = Q.jump p y := by
    obtain ⟨z, _, hz⟩ := left_grid S y
    rw [jump, jump, P.prior_eq p y z (fun x hx => hz x (hs hx)),
      Q.prior_eq p y z (fun x hx => hz x (ht hx)), he]
  have hu : Q.energy S = P.energy S := by simp only [energy, eq 1 h₁, eq 2 h₂]
  have hq := (Q.certificate S ht).mp (hu.trans ((P.certificate S hs).mpr hp))
  exact ⟨hq, P.identifiable Q hp hq h₁ h₂⟩

end Law

/-! ## Two laws with indistinguishable moment curves and different second ranks -/
namespace Example
open Law

private def rows (a b : ℝ) (i : Fin 4) (k : Fin 3) : ℝ :=
  if i.val = 0 then (if k.val = 0 then a else if k.val = 1 then 5 else 6)
  else if i.val = 3 then (if k.val = 0 then 1 else if k.val = 1 then 2 else a)
  else (if k.val = 0 then 1 else if k.val = 1 then b else 5)

private def model (a b : ℝ) (ha : 2 < a) (ha' : a < 5) (hb : 1 < b) (hb' : b < 5) :
    Law (Fin 4) 3 where
  x := rows a b
  w := fun _ => 1/4
  pos := fun _ => by norm_num
  total := by norm_num [Fin.sum_univ_succ]
  sorted := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [rows, Fin.lt_def] <;> linarith

def A := model 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def B := model 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem outside (t : ℝ) (h : (3:ℝ) ≤ t ↔ (4:ℝ) ≤ t) (p : ℕ) :
    A.moment p t = B.moment p t := by
  apply sum_congr rfl
  intro i _
  have he : A.count i t = B.count i t := by
    unfold Law.count
    congr 1
    ext k
    fin_cases i <;> fin_cases k <;> norm_num [A,B,model,rows,h,Fin.val_succ]
  rw [he]
  rfl

theorem same_curves : A.ν₁ = B.ν₁ ∧ A.ν₂ = B.ν₂ := by
  suffices hh : ∀ t, A.ν₁ t = B.ν₁ t ∧ A.ν₂ t = B.ν₂ t from
    ⟨funext (fun t => (hh t).1), funext (fun t => (hh t).2)⟩
  intro t
  by_cases h : (3:ℝ) ≤ t ↔ (4:ℝ) ≤ t
  · exact ⟨outside t h 1, outside t h 2⟩
  have h3 : (3:ℝ) ≤ t := by
    by_contra hh
    exact h ⟨fun u => (hh u).elim, fun u => by linarith⟩
  have h4 : ¬ (4:ℝ) ≤ t := fun ht => h ⟨fun _ => ht, fun _ => h3⟩
  have h1 : (1:ℝ) ≤ t := by linarith
  have h2 : (2:ℝ) ≤ t := by linarith
  have h5 : ¬ (5:ℝ) ≤ t := by linarith
  have h6 : ¬ (6:ℝ) ≤ t := by linarith
  have hc (P : Law (Fin 4) 3) (i : Fin 4) :
      P.count i t = ∑ k : Fin 3, if P.x i k ≤ t then (1:ℕ) else 0 := by
    unfold Law.count
    rw [card_eq_sum_ones, sum_filter]
  simp only [Law.ν₁, Law.ν₂, Law.moment, hc, Fin.sum_univ_succ, Fintype.sum_empty]
  norm_num [A, B, model, rows, Fin.val_succ, h1, h2, h3, h4, h5, h6]

theorem different_cdf : A.cdf 1 3 = 1/4 ∧ B.cdf 1 3 = 3/4 := by
  norm_num [Law.cdf, Fin.sum_univ_succ, A, B, model, rows, Fin.val_succ]

end Example
end RankRecovery


end Original

/-! ## Recovery by finite interpolation -/
noncomputable section
namespace RankRecovery.Grid
open Finset
variable {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] {n k : ℕ}

/- Interpolation on the possible counts, without polynomial imports. -/
theorem interpolate (S : Finset ℕ) (u : Ω → ℕ) (v : Λ → ℕ)
    (w : Ω → ℝ) (z : Λ → ℝ)
    (hu : ∀ i, w i ≠ 0 → u i ∈ S) (hv : ∀ i, z i ≠ 0 → v i ∈ S)
    (hm : ∀ p : ℕ, p < S.card →
      ∑ i, w i * (u i : ℝ)^p = ∑ i, z i * (v i : ℝ)^p)
    (f : ℕ → ℝ) : ∑ i, w i * f (u i) = ∑ i, z i * f (v i) := by
  induction S using Finset.induction_on generalizing w z f with
  | empty =>
    have hw : ∀ i, w i = 0 := fun i => by_contra fun h => notMem_empty _ (hu i h)
    have hz : ∀ i, z i = 0 := fun i => by_contra fun h => notMem_empty _ (hv i h)
    simp [hw, hz]
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hm
    have mass := hm 0 (Nat.zero_lt_succ _)
    simp only [pow_zero, mul_one] at mass
    let g (j : ℕ) := (f j - f a) / ((j : ℝ) - a)
    have decomp (j : ℕ) (b : ℝ) :
        b * f j = (b * ((j : ℝ) - a)) * g j + b * f a := by
      by_cases h : j = a
      · simp [h]
      have h' : (j : ℝ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
      dsimp [g]
      field_simp
      ring
    rw [sum_congr rfl (fun i _ => decomp (u i) (w i)), sum_congr rfl (fun i _ => decomp (v i) (z i))]
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, mass]
    congr 1
    apply ih
    · intro i hi
      rcases mem_insert.mp (hu i (left_ne_zero_of_mul hi)) with h|h
      · simp [h] at hi
      · exact h
    · intro i hi
      rcases mem_insert.mp (hv i (left_ne_zero_of_mul hi)) with h|h
      · simp [h] at hi
      · exact h
    · intro p hp
      have split (b x : ℝ) : b * (x - a) * x ^ p = b * x ^ (p+1) - b * x ^ p * a := by ring
      simp only [split, sum_sub_distrib, ← sum_mul, hm p (by omega), hm (p+1) (by omega)]

def left (G : Finset ℝ) (t : ℝ) := G.filter (· ≤ t)
def right (G : Finset ℝ) (t : ℝ) := G.filter (fun x => ¬ x ≤ t)

theorem sizes (G : Finset ℝ) (t : ℝ) :
    (left G t).card + (right G t).card = G.card := by
  have hd : Disjoint (left G t) (right G t) := by
    exact disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2 (mem_filter.mp h).2
  rw [← card_union_of_disjoint hd]
  congr 1
  ext x
  by_cases h : x ≤ t <;> simp [left,right,h]
  exact fun _ => lt_of_not_ge h

theorem count_range (P : Law Ω n) {G : Finset ℝ} (h : P.support ⊆ G) (t : ℝ) (i : Ω) :
    P.count i t ∈ Icc (n - (right G t).card) (min n (left G t).card) := by
  let S := univ.image (P.x i)
  have hc : S.card = n := by
    simp [S,card_image_of_injective _ (P.sorted i).injective]
  have sub : S ⊆ G := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact h (P.mem_support i j)
  have eq : (left S t).card = P.count i t := by
    unfold left S
    rw [filter_image, card_image_of_injective _ (P.sorted i).injective]
    rfl
  have hl := card_le_card (show left S t ⊆ left G t from filter_subset_filter _ sub)
  have hr := card_le_card (show right S t ⊆ right G t from filter_subset_filter _ sub)
  have ht := sizes S t
  rw [mem_Icc]
  omega

/-- At each cut, matching as many moments as the count width suffices. -/
theorem cut_identified (P : Law Ω n) (Q : Law Λ n)
    (G : Finset ℝ) (hp : P.support ⊆ G) (hq : Q.support ⊆ G) (t : ℝ)
    (width : min n (left G t).card ≤ n - (right G t).card + k)
    (hm : ∀ p, 1 ≤ p → p ≤ k → P.moment p t = Q.moment p t)
    (r : Fin n) : P.cdf r t = Q.cdf r t := by
  let S := Icc (n - (right G t).card) (min n (left G t).card)
  have he (p : ℕ) (h : p < S.card) : P.moment p t = Q.moment p t := by
    by_cases hz : p = 0
    · simp [Law.moment,hz,P.total,Q.total]
    dsimp [S] at h
    rw [Nat.card_Icc] at h
    exact hm p (by omega) (by omega)
  have h := interpolate S (fun i => P.count i t) (fun i => Q.count i t) P.w Q.w
    (fun i _ => count_range P hp t i) (fun i _ => count_range Q hq t i)
    he (fun j => if r.val + 1 ≤ j then 1 else 0)
  simpa only [Law.cdf, P.count_event, Q.count_event, mul_ite, mul_one, mul_zero] using h

/-- The uniform guarantee depends only on the row size and the number of grid points. -/
theorem grid_identified (P : Law Ω n) (Q : Law Λ n)
    (G : Finset ℝ) (hp : P.support ⊆ G) (hq : Q.support ⊆ G)
    (width : min n (G.card - n) ≤ k)
    (hm : ∀ p, 1 ≤ p → p ≤ k → P.moment p = Q.moment p)
    (r : Fin n) : P.cdf r = Q.cdf r := by
  funext t
  apply cut_identified (k := k) P Q G hp hq t
  · have := sizes G t
    omega
  · exact fun p h₁ h₂ => congrFun (hm p h₁ h₂) t

end RankRecovery.Grid
end

/-! ## Counterexamples localized to one cut -/
noncomputable section
namespace RankRecovery.Grid
open Finset
variable {n k : ℕ}

def alt (k j : ℕ) : ℝ := (k.choose j : ℝ) * (-1)^j

theorem cancel (p k : ℕ) (a : ℝ) (hp : p < k) :
    ∑ j ∈ range (k+1), alt k j * (a + j)^p = 0 := by
  induction p generalizing k a with
  | zero =>
    have h := add_pow (-1 : ℝ) 1 k
    simp only [one_pow,mul_one,neg_add_cancel,zero_pow (by omega : k ≠ 0)] at h
    simpa only [alt,pow_zero,mul_one,one_mul,mul_comm] using h.symm
  | succ p ih =>
    cases k with
    | zero => omega
    | succ k =>
      have step (j : ℕ) : alt (k+1) (j+1) * (↑(j+1) : ℝ) =
          -((k:ℝ)+1) * alt k j := by
        have h : ((k+1).choose (j+1) : ℝ) * ((j:ℝ)+1) =
            ((k:ℝ)+1) * (k.choose j : ℝ) := by
          exact_mod_cast (Nat.succ_mul_choose_eq k j).symm
        unfold alt
        push_cast
        rw [pow_succ]
        rw [show (↑((k+1).choose (j+1)) : ℝ) * ((-1:ℝ)^j * -1) * (↑j + 1) = -(↑((k+1).choose (j+1)) * (↑j + 1)) * (-1:ℝ)^j by ring, h]
        ring
      have split (j : ℕ) :
          alt (k+1) j * (a + j)^(p+1) =
          a * (alt (k+1) j * (a + j)^p) + alt (k+1) j * j * (a + j)^p := by ring
      simp only [split, sum_add_distrib, ← mul_sum, ih (k+1) a (by omega), mul_zero, zero_add]
      rw [sum_range_succ']
      simp only [step, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have h := congrArg (fun x : ℝ => -((k:ℝ)+1) * x) (ih k (a+1) (by omega))
      dsimp only at h
      rw [mul_sum, mul_zero] at h
      refine Eq.trans (sum_congr rfl ?_) h
      intro j _
      push_cast
      ring

/-- A signed binomial combination kills a unit increment of every observed power. -/
theorem cancel_steps (k p : ℕ) (a : ℝ) (hp : p ≤ k) :
    ∑ j ∈ range (k+1), ((k.choose j : ℝ) * ((-1:ℝ)^j *
      ((a + j + 1)^p - (a + j)^p))) = 0 := by
  have h := cancel p (k+1) a (by omega)
  simp only [alt, mul_assoc] at h
  rw [sum_choose_succ_mul (fun i _ => (-1:ℝ)^i * (a + i)^p)] at h
  rw [← sum_add_distrib] at h
  rw [← neg_eq_zero, ← sum_neg_distrib]
  refine Eq.trans (sum_congr rfl ?_) h
  intro j _
  rw [pow_succ]
  push_cast
  ring

private theorem take_card (G : Finset ℝ) (k : ℕ) (h : k ≤ G.card) :
    ∃ B : Finset ℝ, B ⊆ G ∧ B.card = k := by
  refine ⟨univ.image (G.orderEmbOfCardLe h), ?_, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact G.orderEmbOfCardLe_mem h i
  · simp [card_image_of_injective _ (G.orderEmbOfCardLe h).injective]

private def wt (k : ℕ) (j : Fin (k+1)) : ℝ := (k.choose j.val : ℝ) / (2:ℝ)^k

private def pick (b : ℝ) (j : ℕ) (y z : ℝ) := if (-1:ℝ)^j = b then y else z

private def make (B : Fin (k+1) → Finset ℝ) (y z : ℝ)
    (hB : ∀ i, (B i).card + 1 = n) (hy : ∀ i, y ∉ B i) (hz : ∀ i, z ∉ B i)
    (b : ℝ) : Law (Fin (k+1)) n where
  x := fun i => (insert (pick b i.val y z) (B i)).orderEmbOfFin (by
    rw [card_insert_of_notMem, hB]
    unfold pick
    split
    · exact hy i
    · exact hz i)
  w := wt k
  pos := fun i => div_pos (by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ i.isLt))
    (pow_pos (by norm_num) _)
  total := by
    unfold wt
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j => (k.choose j : ℝ))]
    rw [← Nat.cast_sum,Nat.sum_range_choose]
    push_cast
    rw [← div_eq_mul_inv]
    exact div_self (pow_ne_zero _ (by norm_num))
  sorted := fun _ => OrderEmbedding.strictMono _

private theorem count_make (B : Fin (k+1) → Finset ℝ) (y z : ℝ)
    (hB : ∀ i, (B i).card + 1 = n) (hy : ∀ i, y ∉ B i) (hz : ∀ i, z ∉ B i)
    (b : ℝ) (i : Fin (k+1)) (t : ℝ) :
    (make B y z hB hy hz b).count i t =
      (left (B i) t).card + (if pick b i.val y z ≤ t then 1 else 0) := by
  let P := make B y z hB hy hz b
  have h : univ.image (P.x i) = insert (pick b i.val y z) (B i) := by
    exact image_orderEmbOfFin_univ _ _
  have g : P.count i t = (left (univ.image (P.x i)) t).card := by
    rw [left,filter_image,card_image_of_injective _ (P.sorted i).injective]
    rfl
  change P.count i t = _
  rw [g, h, left, filter_insert]
  split
  · rw [card_insert_of_notMem]
    · rfl
    · intro he
      have hn := (mem_filter.mp he).1
      unfold pick at hn
      split at hn
      · exact hy i hn
      · exact hz i hn
  · rfl

private theorem build_rows (G : Finset ℝ) (t y z : ℝ) (a : ℕ)
    (hy : y ∈ left G t) (hz : z ∈ right G t)
    (hL : a+k+1 ≤ (left G t).card) (hR : n ≤ a + (right G t).card)
    (hn : a+k+1 ≤ n) (i : Fin (k+1)) :
    ∃ B : Finset ℝ, B ⊆ G ∧ B.card + 1 = n ∧ y ∉ B ∧ z ∉ B ∧
      (left B t).card = a + i.val := by
  obtain ⟨D,hD,hd⟩ := take_card ((left G t).erase y) (a+i.val)
    (by rw [card_erase_of_mem hy]; omega)
  obtain ⟨E,hE,he⟩ := take_card ((right G t).erase z) (n-(a+i.val)-1)
    (by rw [card_erase_of_mem hz]; omega)
  have f {x} (h : x ∈ D) := mem_filter.mp (mem_erase.mp (hD h)).2
  have g {x} (h : x ∈ E) := mem_filter.mp (mem_erase.mp (hE h)).2
  have dis : Disjoint D E := disjoint_left.mpr fun _ h h' => (g h').2 (f h).2
  refine ⟨D ∪ E,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (mem_union.mp hx).elim (fun h => (f h).1) (fun h => (g h).1)
  · rw [card_union_of_disjoint dis,hd,he]
    omega
  · intro h
    exact (mem_union.mp h).elim (fun q => (mem_erase.mp (hD q)).1 rfl)
      (fun q => (g q).2 (mem_filter.mp hy).2)
  · intro h
    exact (mem_union.mp h).elim (fun q => (mem_filter.mp hz).2 (f q).2)
      (fun q => (mem_erase.mp (hE q)).1 rfl)
  · rw [← hd]
    congr 1
    ext x
    constructor
    · intro h
      obtain ⟨hu,ht⟩ := mem_filter.mp h
      exact (mem_union.mp hu).resolve_right (fun q => (g q).2 ht)
    · exact fun h => mem_filter.mpr ⟨mem_union_left _ h,(f h).2⟩

private theorem to_grid (G : Finset ℝ) (B : Fin (k+1) → Finset ℝ) (y z : ℝ)
    (hB : ∀ i, (B i).card + 1 = n) (hy : ∀ i, y ∉ B i) (hz : ∀ i, z ∉ B i)
    (hsub : ∀ i, B i ⊆ G) (h₁ : y ∈ G) (h₂ : z ∈ G) (b : ℝ) :
    (make B y z hB hy hz b).support ⊆ G := by
  intro x hx
  obtain ⟨⟨i,r⟩,_,rfl⟩ := mem_image.mp hx
  have ha : pick b i.val y z ∈ G := by unfold pick; split <;> assumption
  exact insert_subset ha (hsub i) (orderEmbOfFin_mem _ _ r)

private theorem balanced (a k p : ℕ) (hp : p ≤ k)
    (x y : Fin (k+1) → ℕ)
    (hx : ∀ j, x j = a + j.val + (if (-1:ℝ)^j.val = 1 then 1 else 0))
    (hy : ∀ j, y j = a + j.val + (if (-1:ℝ)^j.val = -1 then 1 else 0)) :
    ∑ j, wt k j * (x j : ℝ)^p = ∑ j, wt k j * (y j : ℝ)^p := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  let f (i : ℕ) := (k.choose i : ℝ) * ((-1:ℝ)^i *
    (((a:ℝ)+i+1)^p - ((a:ℝ)+i)^p))
  have can : ∑ j : Fin (k+1), f j.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range f]
    exact cancel_steps k p a hp
  have H : ∑ j : Fin (k+1), f j.val * ((2:ℝ)^k)⁻¹ = 0 := by
    rw [← sum_mul, can, zero_mul]
  refine Eq.trans (sum_congr rfl ?_) H
  intro j _
  rw [hx,hy]
  rcases neg_one_pow_eq_or ℝ j.val with h|h <;>
    norm_num [wt, f, h, div_eq_mul_inv] <;> ring

private theorem rank_gap (P Q : Law (Fin (k+1)) n) (a : ℕ) (ha : a+k+1 ≤ n)
    (t : ℝ) (hw : P.w = wt k) (hw' : Q.w = wt k)
    (hx : ∀ j, P.count j t = a + j.val + (if (-1:ℝ)^j.val = 1 then 1 else 0))
    (hy : ∀ j, Q.count j t = a + j.val + (if (-1:ℝ)^j.val = -1 then 1 else 0))
    (i : Fin (k+1)) :
    P.cdf ⟨a+i.val,by omega⟩ t - Q.cdf ⟨a+i.val,by omega⟩ t =
    (-1:ℝ)^i.val * wt k i := by
  unfold Law.cdf
  rw [← sum_sub_distrib]
  simp only [P.count_event, Q.count_event, hw, hw', hx, hy]
  rw [sum_eq_single i]
  · rcases neg_one_pow_eq_or ℝ i.val with h|h <;> norm_num [h]
  · intro j _ hj
    have ne : j.val ≠ i.val := fun e => hj (Fin.ext e)
    have h : ∀ b : ℝ, a + i.val + 1 ≤ a + j.val + (if (-1:ℝ)^j.val = b then 1 else 0)
          ↔ i.val < j.val := by intro b; split <;> omega
    simp only [h,sub_self]
  · simp

/-- The laws agree row by row in their counts outside one cut.
At the cut the signed difference at rank a+i+1 is the alternating binomial weight. -/
theorem hidden_cut (G : Finset ℝ) (t : ℝ) (a : ℕ)
    (hL : a+k+1 ≤ (left G t).card) (hR : n ≤ a + (right G t).card)
    (hn : a+k+1 ≤ n) :
    ∃ P Q : Law (Fin (k+1)) n, P.support ⊆ G ∧ Q.support ⊆ G ∧
      (∀ u, left G u ≠ left G t → ∀ i, P.count i u = Q.count i u) ∧
      (∀ p, p ≤ k → P.moment p = Q.moment p) ∧
      (∀ i : Fin (k+1),
        P.cdf ⟨a+i.val,by omega⟩ t - Q.cdf ⟨a+i.val,by omega⟩ t =
        (-1:ℝ)^i.val * ((k.choose i.val : ℝ) / 2^k)) := by
  have lp : (left G t).Nonempty := card_pos.mp (by omega)
  have rp : (right G t).Nonempty := card_pos.mp (by omega)
  let y := (left G t).max' lp
  let z := (right G t).min' rp
  have hy : y ∈ left G t := max'_mem _ _
  have hz : z ∈ right G t := min'_mem _ _
  choose B sub card by' bz bc using build_rows G t y z a hy hz hL hR hn
  let M := make B y z card by' bz
  have atcut (b : ℝ) (u : ℝ) (hu : left G u = left G t) (i : Fin (k+1)) :
      (M b).count i u = a + i.val + (if (-1:ℝ)^i.val = b then 1 else 0) := by
    have hu' (x : ℝ) (hx : x ∈ G) : x ≤ u ↔ x ≤ t := by
      have hh := congrArg (fun s : Finset ℝ => x ∈ s) hu
      simpa only [left,mem_filter,hx,true_and,eq_iff_iff] using hh
    have same : left (B i) u = left (B i) t := by
      ext x
      by_cases h : x ∈ B i
      · simp only [left,mem_filter,hu' x (sub i h)]
      · simp [left,h]
    have yy := (hu' y (mem_filter.mp hy).1).mpr (mem_filter.mp hy).2
    have zz := mt (hu' z (mem_filter.mp hz).1).mp (mem_filter.mp hz).2
    dsimp only [M]
    rw [count_make, same, bc]
    unfold pick
    split <;> rfl
  have outside (u : ℝ) (hu : left G u ≠ left G t) (i : Fin (k+1)) :
      (M 1).count i u = (M (-1)).count i u := by
    have h : y ≤ u ↔ z ≤ u := by
      constructor
      · intro le
        by_contra gt
        apply hu
        ext x
        constructor
        · intro hx
          obtain ⟨mem, hxu⟩ := mem_filter.mp hx
          refine mem_filter.mpr ⟨mem,?_⟩
          by_contra hxt
          exact gt (le_trans (min'_le _ x (mem_filter.mpr ⟨mem,hxt⟩)) hxu)
        · intro hx
          exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (le_max' _ x hx).trans le⟩
      · intro le
        exact (mem_filter.mp hy).2.trans ((lt_of_not_ge (mem_filter.mp hz).2).le.trans le)
    dsimp only [M]
    rw [count_make,count_make]
    unfold pick
    by_cases hzu : z ≤ u
    · have hyu := h.mpr hzu
      have e (b : ℝ) : (if (-1:ℝ)^i.val = b then y else z) ≤ u := by split <;> assumption
      rw [if_pos (e 1), if_pos (e (-1))]
    · have hyu := mt h.mp hzu
      have e (b : ℝ) : ¬ (if (-1:ℝ)^i.val = b then y else z) ≤ u := by split <;> assumption
      rw [if_neg (e 1), if_neg (e (-1))]
  have subM := to_grid G B y z card by' bz sub (mem_filter.mp hy).1 (mem_filter.mp hz).1
  refine ⟨M 1, M (-1), subM _, subM _, outside, ?_,
    rank_gap _ _ a hn t rfl rfl (atcut 1 t rfl) (atcut (-1) t rfl)⟩
  intro p hp
  funext u
  by_cases hu : left G u = left G t
  · exact balanced a k p hp _ _ (atcut 1 u hu) (atcut (-1) u hu)
  · unfold Law.moment
    simp only [outside u hu]
    rfl
end RankRecovery.Grid
end

/-! ## Sharp size of the ambiguity -/
noncomputable section
namespace RankRecovery.Grid
open Finset
variable {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] {n k : ℕ}

private def mass (P : Law Ω n) (t : ℝ) (a : ℕ) (j : ℕ) :=
  ∑ i, if P.count i t = a+j then P.w i else 0

private theorem group_counts (P : Law Ω n) (t : ℝ) (a : ℕ)
    (h : ∀ i, P.count i t ∈ Icc a (a+k+1)) (f : ℕ → ℝ) :
    ∑ j : Fin (k+2), mass P t a j.val * f (a+j.val) = ∑ i, P.w i * f (P.count i t) := by
  simp only [mass, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hx := mem_Icc.mp (h i)
  let r : Fin (k+2) := ⟨P.count i t - a, by omega⟩
  have he : P.count i t = a + r.val := by dsimp [r]; omega
  rw [sum_eq_single r]
  · rw [if_pos he, ← he]
  · intro j _ hj
    have nd : P.count i t ≠ a + j.val := fun e => hj (Fin.ext (by omega))
    rw [if_neg nd,zero_mul]
  · simp

private theorem mass_total (P : Law Ω n) (t : ℝ) (a : ℕ)
    (h : ∀ i, P.count i t ∈ Icc a (a+k+1)) :
    ∑ j : Fin (k+2), mass P t a j.val = 1 := by
  simpa only [mul_one,P.total] using group_counts P t a h (fun _ => 1)

/-- The alternating binomial vector spans the moment nullspace at the first missing order. -/
theorem first_nullspace (D : Fin (k+2) → ℝ) (a : ℕ)
    (hm : ∀ p : ℕ, p ≤ k → ∑ j, D j * ((↑(a+j.val) : ℝ)^p) = 0) :
    ∀ j, D j = D 0 * alt (k+1) j.val := by
  let S := (range (k+2)).erase 0
  let u := fun j : Fin (k+2) => a+j.val
  let T := S.image (fun i => a+i)
  have hc : T.card ≤ k+1 := by
    refine le_trans card_image_le ?_
    dsimp [S]
    rw [card_erase_of_mem (by simp),card_range]
    omega
  let w := fun j : Fin (k+2) => D j - D 0 * alt (k+1) j.val
  have ws (j) (hj : w j ≠ 0) : u j ∈ T := by
    have h0 : j.val ≠ 0 := by
      intro h
      have hh : j = 0 := Fin.ext h
      simp [w,hh,alt] at hj
    exact mem_image.mpr ⟨j.val,mem_erase.mpr ⟨h0,mem_range.mpr j.isLt⟩,rfl⟩
  have ms (p : ℕ) (hp : p < T.card) :
      ∑ j, w j * (u j : ℝ)^p = ∑ j : Fin (k+2), (0:ℝ) * (u j : ℝ)^p := by
    have hn : ∑ j : Fin (k+2), alt (k+1) j.val * (↑(a+j.val) : ℝ)^p = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => alt (k+1) j * (↑(a+j) : ℝ)^p)]
      simp only [Nat.cast_add]
      exact cancel p (k+1) a (by omega)
    simp only [w,u,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,hm p (by omega),hn,
      zero_mul,sum_const_zero,mul_zero,sub_zero]
  intro j
  have test := interpolate T u u w (fun _ => 0) ws (by simp) ms
    (fun x => if x = u j then 1 else 0)
  have inj (i : Fin (k+2)) : u i = u j ↔ i = j := by simp [u, Fin.ext_iff]
  simp only [inj, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at test
  exact sub_eq_zero.mp test

private theorem alt_tail (k : ℕ) (i : Fin (k+1)) :
    ∑ j : Fin (k+2), alt (k+1) j.val * (if i.val < j.val then 1 else 0) =
      -alt k i.val := by
  let f (j : ℕ) := (-1:ℝ)^j * (if i.val < j then 1 else 0)
  rw [Fin.sum_univ_eq_sum_range (fun j => alt (k+1) j * (if i.val < j then 1 else 0))]
  simp only [alt,mul_assoc]
  rw [sum_choose_succ_mul (fun j _ => f j), ← sum_add_distrib, sum_eq_single i.val]
  · simp [f,pow_succ]
  · intro j _ h
    by_cases hj : i.val < j
    · simp [f,hj,show i.val < j+1 by omega,pow_succ]
    · simp [f,hj,show ¬i.val < j+1 by omega]
  · exact fun h => False.elim (h (mem_range.mpr i.isLt))

/-- The best possible pointwise bound, valid for arbitrary laws and arbitrary k. -/
theorem gap_bound (P : Law Ω n) (Q : Law Λ n) (a : ℕ) (t : ℝ)
    (hp : ∀ i, P.count i t ∈ Icc a (a+k+1)) (hq : ∀ i, Q.count i t ∈ Icc a (a+k+1))
    (hm : ∀ p, 1 ≤ p → p ≤ k → P.moment p t = Q.moment p t)
    (i : Fin (k+1)) (hi : a+i.val < n) :
    |P.cdf ⟨a+i.val,hi⟩ t - Q.cdf ⟨a+i.val,hi⟩ t| ≤ (k.choose i.val : ℝ) / 2^k := by
  let D (j : Fin (k+2)) := mass P t a j.val - mass Q t a j.val
  have eq (f : ℕ → ℝ) : ∑ j, D j * f (a+j.val) =
      (∑ x, P.w x * f (P.count x t)) - ∑ x, Q.w x * f (Q.count x t) := by
    simp only [D,sub_mul,sum_sub_distrib, group_counts P t a hp f, group_counts Q t a hq f]
  have hD (p : ℕ) (h : p ≤ k) : ∑ j, D j * (↑(a+j.val) : ℝ)^p = 0 := by
    rw [eq (fun x => (x:ℝ)^p)]
    by_cases hz : p = 0
    · simp [hz,P.total,Q.total]
    exact sub_eq_zero.mpr (hm p (by omega) h)
  have vec := first_nullspace D a hD
  have absalt (p j : ℕ) : |alt p j| = (p.choose j : ℝ) := by
    simp [alt,abs_mul,abs_pow]
  have l1 : |D 0| * 2^(k+1) ≤ 2 := by
    calc
      _ = ∑ j : Fin (k+2), |D j| := by
        have h : ∑ j : Fin (k+2), ((k+1).choose j.val : ℝ) = 2^(k+1) := by
          rw [Fin.sum_univ_eq_sum_range (fun j => ((k+1).choose j : ℝ)), ← Nat.cast_sum,
            Nat.sum_range_choose]
          push_cast
          rfl
        rw [← h,mul_sum]
        apply sum_congr rfl
        intro j _
        conv_rhs => rw [vec j,abs_mul,absalt]
      _ ≤ ∑ j : Fin (k+2), (mass P t a j.val + mass Q t a j.val) := by
        apply sum_le_sum
        intro j _
        have pp : 0 ≤ mass P t a j.val :=
          sum_nonneg fun x _ => by split; exact (P.pos x).le; exact le_rfl
        have pq : 0 ≤ mass Q t a j.val :=
          sum_nonneg fun x _ => by split; exact (Q.pos x).le; exact le_rfl
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg pp,abs_of_nonneg pq])
      _ = 2 := by rw [sum_add_distrib,mass_total P t a hp,mass_total Q t a hq]; norm_num
  have val := eq (fun j => if a+i.val+1 ≤ j then 1 else 0)
  have hlt (j : Fin (k+2)) : a+i.val+1 ≤ a+j.val ↔ i.val < j.val := by omega
  simp only [hlt,mul_ite,mul_one,mul_zero] at val
  have hval : (P.cdf ⟨a+i.val,hi⟩ t - Q.cdf ⟨a+i.val,hi⟩ t) =
       D 0 * (-alt k i.val) := by
    simp only [Law.cdf, P.count_event,Q.count_event, ← val]
    rw [← alt_tail,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [vec j]
    split <;> simp
  rw [hval,abs_mul,abs_neg,absalt]
  have h0 : |D 0| * 2^k ≤ 1 := by rw [pow_succ] at l1; linarith
  apply (le_div_iff₀ (pow_pos (by norm_num : (0:ℝ) < 2) k)).mpr
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg _)).trans (by rw [one_mul])
end RankRecovery.Grid
end

/-! ## Uniform recovery on a fixed grid -/
noncomputable section
namespace RankRecovery.Grid
open Finset
variable {n k : ℕ}

/-- The sharp threshold, with rows allowed to use any subset of the grid. -/
theorem threshold_iff (G : Finset ℝ) (n k : ℕ) :
    (∀ (Ω Λ : Type) [Fintype Ω] [Fintype Λ] (P : Law Ω n) (Q : Law Λ n),
       P.support ⊆ G → Q.support ⊆ G →
       (∀ p, 1 ≤ p → p ≤ k → P.moment p = Q.moment p) →
       ∀ r : Fin n, P.cdf r = Q.cdf r) ↔ min n (G.card - n) ≤ k := by
  constructor
  · intro all
    by_contra h
    let r : Fin G.card := ⟨k,by omega⟩
    let f := G.orderEmbOfFin rfl
    have hl : (left G (f r)).card = k+1 := by
      have hh : univ.image f = G := G.image_orderEmbOfFin_univ _
      calc
        _ = (left (univ.image f) (f r)).card := by rw [hh]
        _ = (Iic r).card := by
          rw [left,filter_image,card_image_of_injective _ f.injective]
          congr 1
          ext i
          simp
        _ = k+1 := by simp [r]
    have hr := sizes G (f r)
    obtain ⟨P,Q,hp,hq,_,hm,hgap⟩ := hidden_cut (k := k) (n := n) G (f r) 0
      (by omega) (by omega) (by omega)
    have eq := all (Fin (k+1)) (Fin (k+1)) P Q hp hq (fun p _ h' => hm p h')
    have hz := hgap 0
    rw [eq,sub_self] at hz
    simp at hz
    exact (pow_ne_zero k (by norm_num : (2:ℝ) ≠ 0)) hz.symm
  · intro w Ω Λ _ _ P Q hp hq hm r
    exact grid_identified P Q G hp hq w hm r
end RankRecovery.Grid
end

-- Audit
#check RankRecovery.Law.mem_support
#print axioms RankRecovery.Law.mem_support
#check RankRecovery.Law.isolated_implies_separate
#print axioms RankRecovery.Law.isolated_implies_separate
#check RankRecovery.Law.counts_at
#print axioms RankRecovery.Law.counts_at
#check RankRecovery.Law.unchanged
#print axioms RankRecovery.Law.unchanged
#check RankRecovery.Law.atom_pos
#print axioms RankRecovery.Law.atom_pos
#check RankRecovery.Law.slope_injective
#print axioms RankRecovery.Law.slope_injective
#check RankRecovery.Law.jump_eq
#print axioms RankRecovery.Law.jump_eq
#check RankRecovery.Law.jumps_at
#print axioms RankRecovery.Law.jumps_at
#check RankRecovery.Law.recover_rank
#print axioms RankRecovery.Law.recover_rank
#check RankRecovery.Law.decode_at
#print axioms RankRecovery.Law.decode_at
#check RankRecovery.Law.reconstruct
#print axioms RankRecovery.Law.reconstruct
#check RankRecovery.Law.left_grid
#print axioms RankRecovery.Law.left_grid
#check RankRecovery.Law.prior_eq
#print axioms RankRecovery.Law.prior_eq
#check RankRecovery.Law.identifiable
#print axioms RankRecovery.Law.identifiable
#check RankRecovery.Law.exact_iff
#print axioms RankRecovery.Law.exact_iff
#check RankRecovery.Law.count_event
#print axioms RankRecovery.Law.count_event
#check RankRecovery.Law.observable_support
#print axioms RankRecovery.Law.observable_support
#check RankRecovery.Law.score_identity
#print axioms RankRecovery.Law.score_identity
#check RankRecovery.Law.error_zero
#print axioms RankRecovery.Law.error_zero
#check RankRecovery.Law.energy_gap
#print axioms RankRecovery.Law.energy_gap
#check RankRecovery.Law.energy_le
#print axioms RankRecovery.Law.energy_le
#check RankRecovery.Law.certificate
#print axioms RankRecovery.Law.certificate
#check RankRecovery.Law.identified
#print axioms RankRecovery.Law.identified
#check RankRecovery.Example.same_curves
#print axioms RankRecovery.Example.same_curves
#check RankRecovery.Example.different_cdf
#print axioms RankRecovery.Example.different_cdf
#check RankRecovery.Grid.sizes
#print axioms RankRecovery.Grid.sizes
#check RankRecovery.Grid.count_range
#print axioms RankRecovery.Grid.count_range
#check RankRecovery.Grid.cut_identified
#print axioms RankRecovery.Grid.cut_identified
#check RankRecovery.Grid.grid_identified
#print axioms RankRecovery.Grid.grid_identified
#check RankRecovery.Grid.cancel_steps
#print axioms RankRecovery.Grid.cancel_steps
#check RankRecovery.Grid.hidden_cut
#print axioms RankRecovery.Grid.hidden_cut
#check RankRecovery.Grid.first_nullspace
#print axioms RankRecovery.Grid.first_nullspace
#check RankRecovery.Grid.gap_bound
#print axioms RankRecovery.Grid.gap_bound
#check RankRecovery.Grid.threshold_iff
#print axioms RankRecovery.Grid.threshold_iff
