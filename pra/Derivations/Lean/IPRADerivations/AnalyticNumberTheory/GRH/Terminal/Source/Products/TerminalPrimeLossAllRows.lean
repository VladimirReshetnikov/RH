import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllocation
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicDyadic
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound
import IPRADerivations.Core.BinderTactics

/-! Every row of the original loss sum is paid by the same finite
harmonic allocation. The exceptional level contributes one slot. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossAllRows

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (hB)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP)
open LeanProofs.IPRA.Common (eqb_le_one one_le_of_pos sg_le_one)
open LeanProofs.IPRA.Signum (sg)
open TerminalOriginalPrimeLoss (level level_at numerator smallNonsplit small_zero_at_cutoff zero_outside)
open TerminalOriginalPrimeLossCharge (unitCharge)
open TerminalPrimeLossAllocation (available ordinary_allocation level_allocation)
open PrimeRemainderHarmonicBound (logNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem small_bit (d p N : PTm n) :
    Γ ⊢[PRAAx] (smallNonsplit d p N ≐ zero) ⋎ (smallNonsplit d p N ≐ one) := by
  let A := smallNonsplit d p N
  have primeBound : Γ ⊢[PRAAx] le (isP p) one :=
    le_congr (.eqRefl _) (LeanProofs.IPRA.Common.mul_one_right one)
      (LeanProofs.IPRA.Common.mul_le_mul (sg_le_one _) (eqb_le_one _ _))
  have before := LeanProofs.IPRA.Common.mul_le_mul
    (LeanProofs.IPRA.Common.mul_le_mul primeBound (sg_le_one (monus N p)))
    (LeanProofs.IPRA.Common.monus_le_self one (inst2 quadP p d))
  have bound : Γ ⊢[PRAAx] le A one := le_congr (.eqRefl _) (by ipra_ring) before
  refine .orE (zero_or_succ A) (.orI₁ Prf.hyp0) ?_
  exact .orI₂ (le_antisymm bound.wk (one_le_of_pos Prf.hyp0))

private theorem chosen_guards (d p N : PTm n) (hit : Γ ⊢[PRAAx] smallNonsplit d p N ≐ one) :
    Γ ⊢[PRAAx] Primes.prime p ⋏ lt p N := by
  have prime : Γ ⊢[PRAAx] isP p ≐ one := by
    refine .orE (isP_01 p) ?_ Prf.hyp0
    have z : ((isP p ≐ zero) :: Γ) ⊢[PRAAx] smallNonsplit d p N ≐ zero := by
      have disabled : ((isP p ≐ zero) :: Γ) ⊢[PRAAx] isP p ≐ zero := Prf.hyp0
      unfold smallNonsplit
      ipra_rw [disabled]
      ipra_ring
    exact succ_ne_zero' _ (a := zero) (hit.wk.eqSymm.eqTrans z)
  have near : Γ ⊢[PRAAx] lt p N := by
    refine .orE (lt_or_le p N) Prf.hyp0 ?_
    exact succ_ne_zero' _ (a := zero)
      (hit.wk.eqSymm.eqTrans (small_zero_at_cutoff d p N Prf.hyp0))
  exact .andI (prime_of_isP prime) near

theorem funded_at (d p N P m f a b L F M G : PTm n)
    (hm : Γ ⊢[PRAAx] le two m) (hN : Γ ⊢[PRAAx] le one N) (levelAbove : Γ ⊢[PRAAx] le N P)
    (levelPaid : Γ ⊢[PRAAx] le (level N m f b F*logNum M G P)
      (unitCharge f a L (logNum M G N)*fact N)) :
    Γ ⊢[PRAAx] le (numerator d p N P m f a b L F*logNum M G p)
      (available m P N (unitCharge f a L (logNum M G N)) p) := by
  let T := unitCharge f a L (logNum M G N)
  refine .orE (small_bit d p N) ?_ ?_
  · ipra_branch inactive with [hN,levelAbove,levelPaid]
    refine .orE (eq_or_ne p P) ?_ ?_
    · ipra_branch same with [inactive,hN,levelAbove,levelPaid]
      have other := small_zero_at_cutoff d P N levelAbove
      have atP := level_at d N P m f a b L F other
      have atp : ((p ≐ P) :: (smallNonsplit d p N ≐ zero) :: Γ) ⊢[PRAAx] numerator d p N P m f a b L F ≐ level N m f b F := by
        dsimp only [numerator]
        ipra_rw [inactive,eqb_of_eq same,monus_zero]
        ipra_ring
      have log := congrMonus (congrAp2 (sumF hB) (congrMul (.eqRefl M) same) (.eqRefl G))
        (.eqRefl (ap2 (sumF hB) M G))
      have read := congrMul (atp.eqTrans atP.eqSymm) log
      have slot := congrInst2 (oB (TerminalPrimeLossFiniteSum.allocation TerminalPrimeLossSlots.target
        TerminalPrimeLossSlots.weight)) same (.eqRefl (pairT (N*num 4) (TerminalPrimeLossSlots.data m P T (fact N))))
      exact le_congr read.eqSymm slot.eqSymm
        (level_allocation d N P m f a b L F (logNum M G P) T hN other levelPaid)
    · ipra_branch other with [inactive]
      have z := zero_outside d p N P m f a b L F inactive other
      exact le_congr ((congrMul z (.eqRefl _)).eqTrans (zero_mul _)).eqSymm (.eqRefl _) (zero_le _)
  · ipra_branch active with [hm]
    have h := chosen_guards d p N active
    exact ordinary_allocation d p N P m f a b L F (logNum M G p) (logNum M G N)
      hm h.andE₁.andE₁ (le_of_lt h.andE₂) active (harmonic_log_numerator_mono (le_of_lt h.andE₂))

#print axioms funded_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossAllRows
