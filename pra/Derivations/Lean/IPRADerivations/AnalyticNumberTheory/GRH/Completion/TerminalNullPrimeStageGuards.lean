import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.JacobiSplitTwist
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitRowsCoprime
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrincipalLevelModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRamifiedCollision
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource

/-! # Arithmetic guards for a small nonsplit source prime

The determinant divisibilities force every prime of the conductor to
split. Thus an active prime avoids the conductor even when it is the
twist prime. Only the final ramified collision test uses the stronger
residue of the selected candidate modulo 18480. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData

open_ipra
open TerminalGainCofinalSource (ready)
open TerminalOriginalPrimeLoss (smallNonsplit)
open TerminalNullChoice.Stage (baseShift)
open TerminalNullFrame.LiftSubst.Theta (CurveBranch)
open private chosen_guards from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

variable (z : SourceData) {Γ : List (Fm PTm 1)} {c p : PTm 1}

theorem active_prime_guards (rd : Γ ⊢[PRAAx] ready z c)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) z.modulus)
    (step : Γ ⊢[PRAAx] dvd z.modulus (two*(z.twist+one)))
    (active : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one) :
    Γ ⊢[PRAAx] Primes.prime p ⋏ neg (dvd p z.conductor) ⋏ lt p z.far ⋏
      ((p ≐ z.twist) ⋎ (neg (p ≐ z.twist) ⋏ inst2 quadM p z.twist ≐ one)) := by
  unfold ready at rd
  ipra_rcases rd as ⟨hd,_,h3,_,_,_,_,_,_,_,rows,_⟩
  have hq := le_trans (Common.one_le_succ two) h3
  have h16 := dvd_trans_all (dvd_of_multiple (d := num 16) (x := num 18480) (k := num 1155) (by ipra_ring)) orig
  have res := PrincipalLevelModulus.twist_residue _ _ hq h16 step
  have small := chosen_guards _ _ _ active
  have off : Γ ⊢[PRAAx] neg (inst2 quadP p z.twist ≐ one) := by
    ipra_enter [split] with [active]
    exact succ_ne_zero' _ (a := zero) (active.eqSymm.eqTrans
      (mul_eq_zero_of_right (monus_eq_zero_of_eq split)))
  refine .andI small.andE₁ (.andI ?_ (.andI small.andE₂
    (JacobiCharacter.nonsplit_prime_cases hd small.andE₁ off)))
  ipra_enter [hit] with [hq,rows,small,hd,res,step,off]
  have div := ResidueMasks.prime_divisor hq rows small.andE₁ hit
  exact off.impE (JacobiCharacter.split_of_dvd_twice hd res small.andE₁ (dvd_trans_all div step))

/-- Both alternatives use the actual stage. The exponent budget and
the three rank and offset bounds are common to both branches. -/
theorem ordinary_stage_cases (h j g marks t : PTm 1) (rd : Γ ⊢[PRAAx] ready z c)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) z.modulus)
    (step : Γ ⊢[PRAAx] dvd z.modulus (two*(z.twist+one)))
    (res : Γ ⊢[PRAAx] rem z.twist (num 18480) ≐ num 9239)
    (active : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one)
    (rank : Γ ⊢[PRAAx] lt one z.rank) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift z.rank h) (succ two*g))
    (far : Γ ⊢[PRAAx] le z.far (pw p (succ t))) :
    let a := z.primeStage p .inert h j g marks t
    let b := z.primeStage p .ramified h j g marks t
    Γ ⊢[PRAAx] a.valid ⋎ (b.valid ⋏ b.earlyCovered z.lifts zero) := by
  intro a b
  have guards := z.active_prime_guards rd orig step active
  unfold ready at rd
  ipra_rcases rd as ⟨_,_,h3,hD,div,hx,hN,hb,paid,_,_,_,members⟩
  have ok (s : CurveBranch) :
      let v := z.primeStage p s h j g marks t
      Γ ⊢[PRAAx] v.branchCondition ⟶ v.valid := by
    intro v
    ipra_enter [side] with [guards,hD,hx,hN,hb,paid,rank,hh,room,far]
    exact .andI guards.andE₁ (.andI guards.andE₂.andE₁
      (.andI (le_trans Common.one_le_two hD) (.andI hx (.andI hN (.andI hb (.andI paid
        (.andI rank (.andI hh (.andI room (.andI far side))))))))))
  have i := ok .inert
  have r := ok .ramified
  ipra_cases guards.andE₂.andE₂.andE₂ as [same,inert] with [r,i,h3,div,members,orig,res]
  · have valid := r.impE (.andI same (.andI h3 (.andI div members)))
    exact .orI₂ (.andI valid (b.ordinary_ramified_covered z.lifts zero valid rfl orig res))
  exact .orI₁ (i.impE inert)

#print axioms active_prime_guards
#print axioms ordinary_stage_cases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData
