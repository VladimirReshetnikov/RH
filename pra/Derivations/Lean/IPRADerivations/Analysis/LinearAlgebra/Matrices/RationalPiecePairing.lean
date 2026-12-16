import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkOutput
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalDoubleFiber

/-! # A single pair family for a pairing of two matrix sums

Two labels select the individual factors. The same argument works
for a square or for the signed pairing with a complement. A bound
on one matching input suffices for an individual matrix entry. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (member_pair_le)
open GaussianRationalSyntheticBounds (natCode natCode_order)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalClearedSums (rectangle rectangle_bound splitMass)
open RationalMetricTraceInequalities (hsInner hsInner_congr_matEq hsNormSq)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L R W X Y : PTm 2}
variable {G H A B s N I J a b x y z r i j p : PTm n}

theorem from_member (hp : Γ ⊢[PRAAx] lt p N)
    (left : Γ ⊢[PRAAx] inst2 L p a ≐ i) (right : Γ ⊢[PRAAx] inst2 R p b ≐ j)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode r)
      (hsInner G H (inst2 X i x) (inst2 Y j y) s s)) (natCode (inst2 W p z))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r)
      (inst3 (crossBody X Y) i j (crossData G H s x y))) (natCode (splitMass L R W N i j a b z)) :=
  rationalLE_congr (multiply_congr (.eqRefl _) (cross_body_at _ _ _ _ _ _ _ _ _).eqSymm) (.eqRefl _)
    (transitive h (natCode_order _ _ (member_pair_le _ _ hp left right)))

theorem inner_of_pairs (ha : Γ ⊢[PRAAx] matEq A (matSum X I x s) s s)
    (hb : Γ ⊢[PRAAx] matEq B (matSum Y J y s) s s)
    (h : Γ ⊢[PRAAx] rectangle L R W (crossBody X Y) N I J a b z r (crossData G H s x y)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (hsInner G H A B s s)) (natCode (ap2 (sumF W) N z)) := by
  have e := (hsInner_congr_matEq (G₁ := G) (G₂ := H) ha hb).eqTrans (inner_sums _ _ _ _ _ _ _ _ _)
  exact rationalLE_congr (multiply_congr (.eqRefl _) e.eqSymm) (.eqRefl _) (rectangle_bound h)

theorem square_of_pairs (ha : Γ ⊢[PRAAx] matEq A (matSum X I x s) s s)
    (h : Γ ⊢[PRAAx] rectangle L R W (crossBody X X) N I I a b z r (crossData G H s x x)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (hsNormSq G H A s s)) (natCode (ap2 (sumF W) N z)) :=
  inner_of_pairs ha ha h

theorem signed_of_pairs (hb : Γ ⊢[PRAAx] matEq B (matSum Y J y s) s s)
    (full : Γ ⊢[PRAAx] (j ≐ zero) ⟶ matEq A (matSum X I x s) s s)
    (rest : Γ ⊢[PRAAx] neg (j ≐ zero) ⟶ matEq (matSub A B s s) (matSum X I x s) s s)
    (h : Γ ⊢[PRAAx] rectangle L R W (crossBody X Y) N I J a b z r (crossData G H s x y)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (crossValue G H A B s j)) (natCode (ap2 (sumF W) N z)) := by
  unfold crossValue
  ipra_rcases eq_or_ne j zero as e | ne with [hb,full,rest,h]
  · exact rationalLE_congr
      (multiply_congr (.eqRefl _) (RationalArithmetic.select_one _ _ _ (eqb_of_eq e)).eqSymm)
      (.eqRefl _) (inner_of_pairs (full.impE e) hb h)
  exact rationalLE_congr
    (multiply_congr (.eqRefl _) (RationalArithmetic.select_zero _ _ _ (eqb_of_ne ne)).eqSymm)
    (.eqRefl _) (inner_of_pairs (rest.impE ne) hb h)

#print axioms from_member
#print axioms square_of_pairs
#print axioms signed_of_pairs

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
