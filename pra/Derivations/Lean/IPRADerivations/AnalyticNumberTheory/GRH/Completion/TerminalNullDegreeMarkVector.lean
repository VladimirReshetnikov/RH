import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkDecode

/-! Each variable contributes one copy of the degree stride in addition to
its ordinary Kronecker weight. The same stride is used throughout a prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open GaussianRationalReciprocal (power subst_power)
open TerminalFillingKronecker (totalDegree substitutedExponent)
open private degreeBody exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerIndex (d U j : PTm n) := pw (succ d) j + stride d (pw (succ d) U)
ipra_subst powerIndex [pw,subst_ap2]

def markedPowerBody : PTm 2 :=
  power (sndT (var 1)) (powerIndex (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0))

def markedVector (d U z : PTm n) := sequence markedPowerBody U (pairT (pairT d U) z)
ipra_subst markedVector

theorem marked_vector_at (d U z i : PTm n) (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] entry (markedVector d U z) i ≐ power z (powerIndex d U i) := by
  refine (sequence_decode markedPowerBody hi).eqTrans ?_
  ipra_eval [markedPowerBody,subst_power,subst_powerIndex]

def prefixIndex (d U A j : PTm n) :=
  address d (pw (succ d) U) (totalDegree A j) (substitutedExponent A (succ d) j)
ipra_subst prefixIndex [totalDegree,substitutedExponent,subst_ap2,pw]

theorem prefix_zero (d U A : PTm n) : Γ ⊢[PRAAx] prefixIndex d U A zero ≐ zero := by
  unfold prefixIndex address totalDegree substitutedExponent
  ipra_rw [sum_zero,sum_zero]
  ipra_ring

theorem prefix_succ (d U A j : PTm n) :
    Γ ⊢[PRAAx] prefixIndex d U A (succ j) ≐ prefixIndex d U A j + powerIndex d U j * entry A j := by
  have e := exponent_body_at (Γ := Γ) A (succ d) j
  unfold prefixIndex address totalDegree substitutedExponent powerIndex
  ipra_rw [sum_succ,sum_succ,e]
  simp only [degreeBody,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_ring

#print axioms marked_vector_at
#print axioms prefix_zero
#print axioms prefix_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
