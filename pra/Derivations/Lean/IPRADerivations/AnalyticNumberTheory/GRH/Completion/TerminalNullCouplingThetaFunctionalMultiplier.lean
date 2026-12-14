import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelForward
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket

/-! # The local ratio in the functional equation

Above degree two the inert ratio is a multiple of p. The ramified
ratio is the negative of a positive power of the local parameter P.
Both disappear under the projection used for the curve. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open ModularArithmetic (base_divides_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def CurveBranch.localRatio (s : CurveBranch) (q p D R S P j : PTm n) :=
  match s with
  | .inert => scalarVector q D (pw p (monus j two)) (unit (monicPacket q D R S))
  | .ramified => scalarVector q D (pred q) (monicPower q D R S P (monus j two))

theorem CurveBranch.subst_localRatio {m : ℕ} (σ : Fin n → PTm m) (s : CurveBranch) (q p D R S P j : PTm n) :
    Syn.subst σ (s.localRatio q p D R S P j) = s.localRatio (Syn.subst σ q) (Syn.subst σ p)
      (Syn.subst σ D) (Syn.subst σ R) (Syn.subst σ S) (Syn.subst σ P) (Syn.subst σ j) := by
  cases s <;> simp only [localRatio,subst_scalarVector,subst_unit,subst_monicPacket,subst_monicPower,
    pw,subst_ap2,PTm.subst_pred,PTm.subst_monus,two,one,PTm.subst_succ,PTm.subst_zero]

def CurveBranch.parameterZero (s : CurveBranch) (p I P : PTm n) :=
  match s with
  | .inert => le two p
  | .ramified => scalarVector p I one P ≐ digitRows p I zero

theorem CurveBranch.subst_parameterZero {m : ℕ} (σ : Fin n → PTm m) (s : CurveBranch) (p I P : PTm n) :
    (s.parameterZero p I P).subst σ = s.parameterZero (Syn.subst σ p) (Syn.subst σ I) (Syn.subst σ P) := by
  cases s <;> simp only [parameterZero,subst_scalarVector,subst_digitRows,subst_le,Fm.subst_eq,
    two,one,PTm.subst_succ,PTm.subst_zero]

theorem parameter_zero_of_multiple (q p D I R S U V W : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V) :
    Γ ⊢[PRAAx] CurveBranch.ramified.parameterZero p I
      (monicMul q D R S (generatorPower q D R S I) W) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,dim,hR,low,root,inv⟩
  exact project_multiple _ _ _ _ _ _ _ _ hp hq div lo hi dim hR low root

theorem local_ratio_zero (s : CurveBranch) (q p D I R S U V P j : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (z : Γ ⊢[PRAAx] s.parameterZero p I P) (hj : Γ ⊢[PRAAx] lt two j) :
    Γ ⊢[PRAAx] scalarVector p I one (s.localRatio q p D R S P j) ≐ digitRows p I zero := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,dim,hR,low,root,inv⟩
  have pos := le_trans Common.one_le_two hp
  have high := Common.one_le_monus_of_lt _ _ hj
  have scale := fun a A => project_scale p q D I a A pos (le_trans Common.one_le_two hq) div hi
  cases s with
  | inert =>
    exact (scale _ _).eqTrans (scalar_vector_dvd _ _ _ _ pos (base_divides_power _ _ hp high))
  | ramified =>
    change Γ ⊢[PRAAx] scalarVector p I one P ≐ digitRows p I zero at z
    have vanish : Γ ⊢[PRAAx] scalarVector p I one (monicPower q D R S P (monus j two)) ≐
        digitRows p I zero := by
      ipra_rw [Common.pos_of_one_le high,monic_power_succ] using [subst_scalarVector,subst_monicPower]
      refine (project_monic_mul p q D I R S zero _ _ hp hq div lo hi hR low).eqTrans ?_
      exact (mul_pair_congr _ _ _ _ (.eqRefl _) z).eqTrans (empty_product _ _ _ _ _)
    exact (scale _ _).eqTrans ((scalar_right_congr _ _ _ vanish).eqTrans (scalar_zero_vec _ _ _))

#print axioms CurveBranch.subst_localRatio
#print axioms CurveBranch.subst_parameterZero
#print axioms parameter_zero_of_multiple
#print axioms local_ratio_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
