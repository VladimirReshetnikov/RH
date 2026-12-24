import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrincipalProducts
import IPRADerivations.Foundations.SumLabelCongruence

/-! # Extending the parameter of a family of principal products

The array of prime labels can ignore an extra parameter used by the
residue representatives. This preserves each masked product. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.SumLabelFold (fold_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def withPayload (G : PTm 2) : PTm 2 := inst2 G (var 0) (sndT (var 1))

theorem withPayload_at (G : PTm 2) (i r a : PTm n) :
    Γ ⊢[PRAAx] inst2 (withPayload G) i (pairT r a) ≐ inst2 G i a := by
  ipra_eval! [withPayload,subst_inst2]

variable (V : PTm 2) (op : PTm 3) (G : PTm 2)
variable {q h M c j a w : PTm n}

private theorem factor_with_payload (q h M j t u r a w : PTm n) :
    Γ ⊢[PRAAx] inst2 (chooseFactor (withPayload G) V) u
      (pairT j (pairT t (factorData q h M (pairT r a) w))) ≐
      inst2 (chooseFactor G V) u (pairT j (pairT t (factorData q h M a w))) := by
  refine (choose_at (withPayload G) V q h M j t u (pairT r a) w).eqTrans ?_
  exact (congrAdd (congrMul (.eqRefl _) (withPayload_at G u r a)) (.eqRefl _)).eqTrans
    (choose_at G V q h M j t u a w).eqSymm

theorem labelProduct_with_payload (q h M j t r a w : PTm n) :
    Γ ⊢[PRAAx] labelProduct V op (withPayload G) q h M j t (pairT r a) w ≐
      labelProduct V op G q h M j t a w := by
  unfold labelProduct
  refine fold_congr V op _ _ _ _ _ _ ?_
  ipra_enter [hu] using [subst_pairT,subst_factorData,subst_inst2]
  exact factor_with_payload V G _ _ _ _ _ _ _ _ _

private theorem row_with_payload (r : PTm n)
    (row : Γ ⊢[PRAAx] principalRow V op G q h M j a w) :
    Γ ⊢[PRAAx] principalRow V op (withPayload G) q h M j (pairT r a) w := by
  unfold principalRow
  ipra_enter [ht,ut] using [subst_pairT,↓Gcd.subst_gcd]
  exact (labelProduct_with_payload V op G _ _ _ _ _ _ _ _).eqTrans
    ((row.allOpen.wk2.impE ht).impE ut)

theorem products_with_payload (r : PTm n)
    (hprod : Γ ⊢[PRAAx] principalProducts V op G q h M c a w) :
    Γ ⊢[PRAAx] principalProducts V op (withPayload G) q h M c (pairT r a) w := by
  unfold principalProducts
  ipra_enter [hj,b,d] using [subst_pairT,dvd,rem,subst_ap2]
  exact row_with_payload V op G _ (((hprod.allOpen.wk3.impE hj).impE b).impE d)

#print axioms withPayload_at
#print axioms labelProduct_with_payload
#print axioms products_with_payload

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
