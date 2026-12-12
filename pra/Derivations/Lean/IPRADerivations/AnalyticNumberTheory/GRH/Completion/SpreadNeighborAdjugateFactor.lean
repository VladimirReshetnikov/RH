import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAdjugateColumns

/-! For a fixed word the Leibniz product reads just one row of
the replacement column. When the inserted basis vector hits
that row, its factor is one. Multiplying by the desired entry
then yields the product for the full replacement column. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalFiniteProduct (qprod product_index_congr product_split product_succ
  offset_at product_congr_bounded product_canonical)
open GaussianScalarDeterminant (rawProduct factorData subst_factorData factorBody factor_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N t i j w : PTm n}

theorem ordinary (A k w : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (h : Γ ⊢[PRAAx] neg (i ≐ t)) :
    let j := digit N w t
    Γ ⊢[PRAAx] inst2 factorBody i (factorData (basis A N t j) N w) ≐
      inst2 factorBody i (factorData (mix A A N t k) N w) := by
  intro j
  have d := digit_bound N w i hi
  exact ((factor_body_at _ _ _ _).eqTrans (miss _ _ _ d hi h)).eqTrans
    ((factor_body_at _ _ _ _).eqTrans (miss _ _ _ d hi h)).eqSymm

theorem single (A k w : PTm n) (ht : Γ ⊢[PRAAx] lt t N) :
    let j := digit N w t
    Γ ⊢[PRAAx] qmul (cell A j k) (rawProduct (basis A N t j) N w) ≐
      rawProduct (mix A A N t k) N w := by
  intro j
  let x := factorData (basis A N t j) N w
  let y := factorData (mix A A N t k) N w
  let m := monus N (succ t)
  have a : Γ ⊢[PRAAx] qprod factorBody t x ≐ qprod factorBody t y := by
    apply product_congr_bounded
    unfold x y j
    ipra_enter [hi] with [ht] using [subst_factorData,subst_basis,subst_mix,
      Foundations.RuntimePermutationWords.subst_digit]
    exact ordinary _ _ _ (lt_of_lt_of_le hi (le_of_lt ht)) (Common.ne_of_lt hi)
  have b : Γ ⊢[PRAAx] qprod (offB factorBody) m (pairT (succ t) x) ≐
      qprod (offB factorBody) m (pairT (succ t) y) := by
    apply product_congr_bounded
    have e := eq_add_of_le ht
    unfold x y j m
    ipra_enter [hi] with [e] using [subst_factorData,subst_basis,subst_mix,
      Foundations.RuntimePermutationWords.subst_digit]
    refine (offset_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (offset_at _ _ _ _).eqSymm)
    exact ordinary _ _ _ (lt_congr (.eqRefl _) e.eqSymm (by ipra_le sl hi))
      (Order.ne_symm (Common.ne_of_lt (by ipra_le!)))
  have hj := digit_bound N w t ht
  have c : Γ ⊢[PRAAx] inst2 factorBody t x ≐ qone :=
    (factor_body_at _ _ _ _).eqTrans ((basis_hit _ hj ht hj).eqTrans
      (GaussianRationalLagrangeCardinals.delta_equal _ _ (.eqRefl _)))
  have d : Γ ⊢[PRAAx] inst2 factorBody t y ≐ cell A j k :=
    (factor_body_at _ _ _ _).eqTrans (hit _ _ _ hj ht)
  have p := (product_succ factorBody t x (Γ := Γ)).eqTrans
    ((qmul_congr a c).eqTrans (qmul_one_right _ (product_canonical _ _ _)))
  have e := ((qmul_commutative _ _ (Γ := Γ)).eqTrans (qmul_congr (.eqRefl (qprod factorBody t y))
    d.eqSymm)).eqTrans (product_succ _ _ _).eqSymm
  have f := eq_add_of_le ht
  refine (qmul_congr (.eqRefl _) ((product_index_congr factorBody f (.eqRefl x)).eqTrans
    ((product_split _ _ _ _).eqTrans (qmul_congr p b)))).eqTrans ?_
  exact (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr e (.eqRefl _)).eqTrans
    ((product_index_congr factorBody f (.eqRefl y)).eqTrans (product_split _ _ _ _)).eqSymm)

#print axioms single

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate
