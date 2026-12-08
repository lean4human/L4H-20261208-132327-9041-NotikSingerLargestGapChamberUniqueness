-- trureturing-ref: 6a8f937d37846efcc7c664305f7b5038f5239c57
import Target
import D5.S3.Geometry.FiniteGeometry.NotikSingerChamber

open D5.S3.Geometry.FiniteGeometry.NotikSingerChamber

/-- The normalized marks retain the unique oriented differences of D. -/
private theorem notikSingerCutPerfect {m N : ℕ} {D : Fin (m + 1) → ZMod N}
    (hD : NotikSingerPerfectDifference D) (t : (ZMod N)ˣ) (a : ZMod N)
    (e : Fin (m + 1) ≃ Fin (m + 1)) (x : Fin (m + 1) → ℕ)
    (hmarks : ∀ i, (x i : ZMod N) = (t : ZMod N) * D (e i) - a) :
    CyclicPerfectDifference x N := by
  intro d hd hdN
  have hd0 : (d : ZMod N) ≠ 0 := by
    intro h
    exact (not_le_of_gt hdN) (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d N).mp h))
  let residue : ZMod N := (↑t⁻¹ : ZMod N) * (d : ZMod N)
  have hresidue : (t : ZMod N) * residue = (d : ZMod N) := t.mul_inv_cancel_left _
  have hresidue0 : residue ≠ 0 := by
    intro h
    apply hd0
    simpa [h] using hresidue.symm
  let labels := e.prodCongr e
  have hpair (p : Fin (m + 1) × Fin (m + 1)) :
      (p.1 ≠ p.2 ∧ Int.ModEq (N : ℤ) ((x p.2 : ℤ) - (x p.1 : ℤ)) (d : ℤ)) ↔
      ((labels p).1 ≠ (labels p).2 ∧ D (labels p).2 - D (labels p).1 = residue) := by
    change (p.1 ≠ p.2 ∧ Int.ModEq (N : ℤ) ((x p.2 : ℤ) - (x p.1 : ℤ)) (d : ℤ)) ↔
      (e p.1 ≠ e p.2 ∧ D (e p.2) - D (e p.1) = residue)
    rw [e.injective.ne_iff, ← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sub, Int.cast_natCast, hmarks, sub_sub_sub_cancel_right, ← mul_sub]
    rw [← hresidue]
    exact and_congr_right fun _ => (Units.mulLeft t).injective.eq_iff
  obtain ⟨p, hp, hunique⟩ := hD residue hresidue0
  refine ⟨labels.symm p, (hpair _).2 (by simpa using hp), ?_⟩
  intro q hq
  apply labels.injective
  simpa using hunique (labels q) ((hpair q).1 hq)

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm N D hD t a e x G hcut
  obtain ⟨hzero, hx, hG, hmodulus, hgap, hmarks⟩ := hcut
  have hperfect := notikSingerCutPerfect hD t a e x hmarks
  rw [← hmodulus] at hperfect
  exact D5.S3.Geometry.FiniteGeometry.NotikSingerChamber.result
    (Nat.pos_of_ne_zero hm.ne_zero) hzero hx hG hgap hperfect
