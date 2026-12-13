import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitAgreement

/-! Adjoin one more split copy to a chart for an arbitrary earlier representative. R counts the previous copies and M counts their integral coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 265000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open Totient (phi)
open SpreadNeighborLinear (contract contract_at summand summand_at)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborIntegralBasis (Basis shape data subst_data)
open SpreadNeighborTraceTable (gram address subst_address)
open SpreadNeighborTraceProducts (agrees row subst_agrees)
open SpreadNeighborIntegralResidue (holds subst_holds)

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadNeighborPadding (flag_off)
variable (R M : PTm 1) (B C : Basis) (U V W Z : PTm 2)
variable {r a b m f t : PTm n}

def front (m j : PTm n) := eqb (monus (succ j) m) zero
def tail (m j : PTm n) := monus one (front m j)

def coordinate (k l j y : PTm n) :=
  let m := inst1 M y
  sel (eqb k (inst1 R y))
    (tail m j * inst2 V (monus j m) (pairT zero (pairT l y)))
    (front m j * inst2 U j (pairT k (pairT l y)))

def join : PTm 2 :=
  let u := sndT (var 1)
  coordinate R M U V (fstT (var 1)) (fstT u) (var 0) (sndT u)

def adjoin : Basis :=
  ⟨M+C.size,C.modulus,join R M B.first C.first,join R M B.second C.second⟩

ipra_subst front
ipra_subst tail [subst_front]
ipra_subst coordinate [sel,subst_front,subst_tail,subst_inst1,subst_inst2]

theorem join_at (k l j y : PTm n) :
    Γ ⊢[PRAAx] inst2 (join R M U V) j (pairT k (pairT l y)) ≐ coordinate R M U V k l j y := by
  ipra_eval [join,subst_coordinate]

theorem kept (l j y : PTm n) (e : Γ ⊢[PRAAx] inst1 R y ≐ r) (hk : Γ ⊢[PRAAx] lt k r) :
    Γ ⊢[PRAAx] inst2 (join R M U V) j (pairT k (pairT l y)) ≐
      front (inst1 M y) j * inst2 U j (pairT k (pairT l y)) :=
  (join_at _ _ _ _ _ _ _ _).eqTrans (sel_zero (eqb_of_ne (Common.ne_of_lt
    (lt_congr (.eqRefl _) e.eqSymm hk))))

theorem added (l j y : PTm n) (e : Γ ⊢[PRAAx] inst1 R y ≐ r) :
    Γ ⊢[PRAAx] inst2 (join R M U V) j (pairT r (pairT l y)) ≐
      tail (inst1 M y) j * inst2 V (monus j (inst1 M y)) (pairT zero (pairT l y)) :=
  (join_at _ _ _ _ _ _ _ _).eqTrans (sel_one (eqb_of_eq e.eqSymm))

theorem kept_prefix (i j l y : PTm n) (e : Γ ⊢[PRAAx] inst1 R y ≐ r) :
    let z := pairT (pairT j (pairT l y)) (pairT i (pairT l y))
    Γ ⊢[PRAAx] ap2 (sumF (summand (transpose (join R M U V)) (join R M W Z))) r z ≐
      (front (inst1 M y) j * front (inst1 M y) i) *
        ap2 (sumF (summand (transpose U) W)) r z := by
  dsimp only
  ipra_sum_lin on r [hk] with [e] using [subst_front,subst_inst1]
  ipra_rw [summand_at,summand_at,transpose_at,transpose_at,
    kept R M U V _ _ _ e hk,kept R M W Z _ _ _ e hk]
  ipra_ring

#print axioms kept_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
