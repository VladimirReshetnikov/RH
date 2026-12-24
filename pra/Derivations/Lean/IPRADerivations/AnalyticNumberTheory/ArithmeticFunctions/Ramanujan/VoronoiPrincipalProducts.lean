import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFixedEntries
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrincipalTests

/-! # A principal product test independent of the signed array

The product condition concerns only the selected prime labels. Neither
the signed array nor its residue representatives occur in that condition.
The comparison with the signed coefficients is made once on the units. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.SumLabelFold (fold subst_fold)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (V : PTm 2) (op : PTm 3) (C G : PTm 2)
variable {q h M m j c v a w : PTm n}

def labelProduct (q h M j t a w : PTm n) :=
  fold V op (chooseFactor G V) M (pairT j (pairT t (factorData q h M a w))) w
ipra_subst labelProduct [subst_fold,subst_pairT,subst_factorData]

def principalRow (q h M j a w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ (gcd (var 0) (Syn.shift M) ≐ one) ⟶
    labelProduct V op G (Syn.shift q) (Syn.shift h) (Syn.shift M) (Syn.shift j)
      (var 0) (Syn.shift a) (Syn.shift w) ≐ inst2 V zero (Syn.shift w))
ipra_subst principalRow [↓Gcd.subst_gcd,subst_labelProduct,subst_inst2]

def principalProducts (q h M c a w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶ neg (dvd (Syn.shift M) (var 0)) ⟶
    neg (dvd (Syn.shift M) (succ (var 0))) ⟶
    principalRow V op G (Syn.shift q) (Syn.shift h) (Syn.shift M) (var 0) (Syn.shift a) (Syn.shift w))
ipra_subst principalProducts [dvd,rem,subst_ap2,subst_principalRow]

theorem translates_of_products (x : ZB)
    (labels : Γ ⊢[PRAAx] primeLabels V C G x M m v a w)
    (row : Γ ⊢[PRAAx] principalRow V op G q h M j a w) :
    Γ ⊢[PRAAx] (fixedProducts V op C G).translates x q h M m j v w (factorData q h M a w) := by
  unfold ProductLabels.translates
  ipra_enter [ht,ut] with [labels] using [subst_primeLabels,subst_factorData,↓Gcd.subst_gcd]
  exact .andI (fixed_entries V C G x op _ _ _ _ labels) ((row.allOpen.wk2.impE ht).impE ut)

theorem family_of_products (x : ZB)
    (labels : Γ ⊢[PRAAx] primeLabels V C G x M m v a w)
    (rows : Γ ⊢[PRAAx] principalProducts V op G q h M c a w) :
    Γ ⊢[PRAAx] (fixedProducts V op C G).family x q h M m c v w (factorData q h M a w) := by
  unfold ProductLabels.family
  ipra_enter [hj,b,d] with [labels] using [subst_primeLabels,subst_factorData,dvd,rem,subst_ap2]
  exact translates_of_products V op C G x labels (((rows.allOpen.wk3.impE hj).impE b).impE d)

#print axioms subst_labelProduct
#print axioms subst_principalRow
#print axioms subst_principalProducts
#print axioms translates_of_products
#print axioms family_of_products

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
