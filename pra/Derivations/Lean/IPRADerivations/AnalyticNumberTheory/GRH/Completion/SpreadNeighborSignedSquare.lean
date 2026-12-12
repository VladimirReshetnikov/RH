import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDeterminantScaling

/-! Recover the absolute index from a square equality after
multiplication by a common positive discriminant. Work with the
integer reading of the determinant, so no Gaussian square root
or field division enters the construction. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSignedSquare

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical)
open GaussianTranslatedNonconstant (recode_eq)
open SourceCoefficientReductionSignedScalar (signed signed_mul signed_congr signed_congr_parts
  recode_code)
open SpreadNeighborDeterminantScaling (natural_mul)
open SpreadNeighborIntegral (integral)
open SpreadNeighborIntegralDeterminant (determinant)
open SpreadNeighborCramerClearing (magnitude)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b d Δ X N : PTm n}

theorem read_nat (x : PTm n) :
    Γ ⊢[PRAAx] fstT (fstT (fstT (signed x zero))) ≐ x := by
  have e : Γ ⊢[PRAAx] fstT (fstT (signed x zero)) ≐ pairT (monus x zero) (monus zero x) :=
    (congrFst ((fst_pair _ _).eqTrans (recode_code _))).eqTrans (fst_pair _ _)
  exact ((congrFst e).eqTrans (fst_pair _ _)).eqTrans (monus_zero _)

theorem injective (h : Γ ⊢[PRAAx] signed a zero ≐ signed b zero) :
    Γ ⊢[PRAAx] a ≐ b :=
  (read_nat _).eqSymm.eqTrans ((congrFst (congrFst (congrFst h))).eqTrans (read_nat _))

theorem cancel (hd : Γ ⊢[PRAAx] le one Δ)
    (h : Γ ⊢[PRAAx] qmul (signed Δ zero) (signed (a*a) zero) ≐
      qmul (signed Δ zero) (signed (b*b) zero)) :
    Γ ⊢[PRAAx] a ≐ b := by
  have e := injective ((natural_mul _ _).eqSymm.eqTrans (h.eqTrans (natural_mul _ _)))
  have u := Common.mul_cancel_eq (Common.pos_of_one_le hd) e
  exact le_antisymm (Common.le_of_sq_le (le_congr (.eqRefl _) u (le_refl _)))
    (Common.le_of_sq_le (le_congr u (.eqRefl _) (le_refl _)))

theorem orientation (hd : Γ ⊢[PRAAx] le one Δ)
    (e : Γ ⊢[PRAAx] scalarDet X N ≐ signed a b)
    (h : Γ ⊢[PRAAx] qmul (signed Δ zero) (qmul (scalarDet X N) (scalarDet X N)) ≐
      qmul (signed Δ zero) (signed (d*d) zero)) :
    Γ ⊢[PRAAx] magnitude X N d := by
  ipra_rcases le_total b a as l | l with [hd,e,h]
  · have u : _ ⊢[PRAAx] scalarDet X N ≐ signed (monus a b) zero :=
      e.eqTrans (signed_congr (by ipra_lc natEq (eq_add_of_le l)))
    have s := (qmul_congr u u).eqTrans (natural_mul _ _)
    have v := cancel hd ((qmul_congr (.eqRefl _) s.eqSymm).eqTrans h)
    exact .orI₁ (u.eqTrans (signed_congr_parts v (.eqRefl _)))
  · have u : _ ⊢[PRAAx] scalarDet X N ≐ signed zero (monus b a) :=
      e.eqTrans (signed_congr (by ipra_lc -natEq (eq_add_of_le l)))
    have s : _ ⊢[PRAAx] qmul (scalarDet X N) (scalarDet X N) ≐
        signed (monus b a * monus b a) zero :=
      (qmul_congr u u).eqTrans ((signed_mul _ _ _ _).eqTrans (signed_congr (by ipra_ring)))
    have v := cancel hd ((qmul_congr (.eqRefl _) s.eqSymm).eqTrans h)
    exact .orI₂ (u.eqTrans (signed_congr_parts (.eqRefl _) v))

theorem index (hd : Γ ⊢[PRAAx] le one Δ) (hx : Γ ⊢[PRAAx] integral X N)
    (h : Γ ⊢[PRAAx] qmul (signed Δ zero) (qmul (scalarDet X N) (scalarDet X N)) ≐
      qmul (signed Δ zero) (signed (d*d) zero)) :
    Γ ⊢[PRAAx] magnitude X N d :=
  orientation hd ((recode_eq _ (scalar_det_canonical _ _)).eqSymm.eqTrans (determinant hx)) h

#print axioms index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSignedSquare
