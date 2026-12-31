import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelWitness
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicLevelCover

/-! # Comparing the selected representatives

At any level containing the principal subgroup, two retained points
are equivalent exactly when their selected representatives are. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 59000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open RationalDoubleCoset
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def picked (Y L mask : PTm 2) (N E C P U D b K x i : PTm n) :=
  levelRow Y L mask N E C P U D b K x (levelIndex Y L mask N E C P U D b K x i)

def samePointClass (F : TransportLevel) (L : PTm 2) (E a C P U D K x i j : PTm n) :=
  let h := two*phi P
  let z := payload U h D x
  equivalentAt F L E a (basisTraceGram E C h) U h D K (pairT i z) (pairT j z)

ipra_subst picked [subst_levelRow,subst_levelIndex]
ipra_subst samePointClass [subst_equivalentAt,subst_basisTraceGram,subst_pairT,subst_payload,phi]

variable {Y L mask : PTm 2} {N E a C P U D R b K x i j : PTm n}

theorem picked_iff {F : TransportLevel} {c : PTm n}
    (inc : Γ ⊢[PRAAx] containsPrincipal F (U*(two*phi P)) K c)
    (o : Γ ⊢[PRAAx] traceBasis E a C (two*phi P))
    (t : Γ ⊢[PRAAx] frameTable Y L mask N E a C P U D R x)
    (hi : Γ ⊢[PRAAx] lt i N) (ai : Γ ⊢[PRAAx] neg (inst2 mask i (classArgs E C P U D x) ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N) (aj : Γ ⊢[PRAAx] neg (inst2 mask j (classArgs E C P U D x) ≐ zero))
    (l : Γ ⊢[PRAAx] levelCovered Y L mask N E a C P U D b K x i)
    (r : Γ ⊢[PRAAx] levelCovered Y L mask N E a C P U D b K x j) :
    let same := samePointClass F L E a C P U D c x
    let rep := picked Y L mask N E C P U D b K x
    Γ ⊢[PRAAx] Fm.iff (same i j) (same (rep i) (rep j)) := by
  have fi := frame_table_at t hi ai
  have fj := frame_table_at t hj aj
  dsimp only [levelCovered] at l r
  ipra_rcases l as ⟨_,hl,al,_,il,_⟩
  ipra_rcases r as ⟨_,hr,ar,_,jr,_⟩
  exact equivalent_congr o (frame_point fi) (frame_point fj)
    (frame_point (frame_table_at t hl al)) (frame_point (frame_table_at t hr ar))
    (equivalent_of_level inc o fi il) (equivalent_of_level inc o fj jr)

#print axioms subst_picked
#print axioms subst_samePointClass
#print axioms picked_iff

end LeanProofs.IPRA.Analysis.CyclotomicFrame
