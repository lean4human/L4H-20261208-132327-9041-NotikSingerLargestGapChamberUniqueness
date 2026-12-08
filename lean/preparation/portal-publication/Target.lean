import Mathlib.Algebra.IsPrimePow
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Fin.Basic

/-- Every nonzero residue is the difference of exactly one ordered pair of marks. -/
def NotikSingerPerfectDifference {m N : ℕ} (D : Fin (m + 1) → ZMod N) : Prop :=
  ∀ r : ZMod N, r ≠ 0 →
    ∃! p : Fin (m + 1) × Fin (m + 1), p.1 ≠ p.2 ∧ D p.2 - D p.1 = r

/-- The chamber of real rulers with first mark zero and unit separation in the
order of the labelled reference distances. -/
def NotikSingerRealChamber {m : ℕ} (x : Fin (m + 1) → ℕ) (y : Fin (m + 1) → ℝ) : Prop :=
  y 0 = 0 ∧
    (∀ i j : Fin (m + 1), i < j → 1 ≤ y j - y i) ∧
    (∀ i j k l : Fin (m + 1), i < j → k < l → x j - x i < x l - x k →
      (y j - y i) + 1 ≤ y l - y k)

/-- The sorted marks x represent the unit multiple of D translated by minus a.
The positive omitted gap G is at least every retained gap. -/
def NotikSingerLargestGapCut {m N : ℕ} (D : Fin (m + 1) → ZMod N)
    (t : (ZMod N)ˣ) (a : ZMod N) (e : Fin (m + 1) ≃ Fin (m + 1))
    (x : Fin (m + 1) → ℕ) (G : ℕ) : Prop :=
  x 0 = 0 ∧ StrictMono x ∧ 0 < G ∧ x (Fin.last m) + G = N ∧
    (∀ i : Fin m, x i.succ - x i.castSucc ≤ G) ∧
    ∀ i : Fin (m + 1), (x i : ZMod N) = (t : ZMod N) * D (e i) - a

/-- Notik's conjecture for all prime powers, unit multipliers and largest-gap cuts. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, IsPrimePow m →
    let N := m ^ 2 + m + 1
    ∀ (D : Fin (m + 1) → ZMod N), NotikSingerPerfectDifference D →
      ∀ (t : (ZMod N)ˣ) (a : ZMod N) (e : Fin (m + 1) ≃ Fin (m + 1))
        (x : Fin (m + 1) → ℕ) (G : ℕ), NotikSingerLargestGapCut D t a e x G →
        (∀ i j k l : Fin (m + 1), i < j → k < l →
          x j - x i = x l - x k → (i, j) = (k, l)) ∧
        NotikSingerRealChamber x (fun i => (x i : ℝ)) ∧
        ∀ y : Fin (m + 1) → ℝ, NotikSingerRealChamber x y →
          y (Fin.last m) ≤ (x (Fin.last m) : ℝ) →
          ∀ i : Fin (m + 1), y i = (x i : ℝ)
