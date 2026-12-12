import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalLocalPrimeGain
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-! Decode the finite natural Mangoldt support into the prime and
exponent addresses of the local gain. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerAddress

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrVal)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (ppI val_pw)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The power coordinate is unique, with the original positive
exponent mask retained. -/
theorem delta (p j e : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] sg e*eqb (pw p e) j ≐ ppI p j*eqb e (val p j) := by
  let v := val p j
  refine .orE (eq_or_ne (pw p e) j) ?_ ?_
  · ipra_branch hit with [hp]
    have index := (congrVal (.eqRefl p) hit).eqSymm.eqTrans (val_pw e hp)
    have back := (congrAp2 powF index (.eqRefl p)).eqTrans hit
    have mark := eqb_of_eq hit
    have indexMark := eqb_of_eq index.eqSymm
    have backMark := eqb_of_eq back
    have sign := Common.congrSg index
    change _ ⊢[PRAAx] sg e*eqb (pw p e) j ≐ (sg v*eqb (pw p v) j)*eqb e v
    ipra_rw [mark,indexMark,backMark,sign]
    ipra_ring
  · ipra_branch miss
    refine .orE (eq_or_ne e v) ?_ ?_
    · ipra_branch index with [miss]
      have back : (e ≐ v)::neg (pw p e ≐ j)::Γ ⊢[PRAAx] neg (pw p v ≐ j) := .impI
        (miss.wk.impE ((congrAp2 powF index.wk (.eqRefl p)).eqTrans Prf.hyp0))
      have mark := eqb_of_ne miss
      have backMark := eqb_of_ne back
      change _ ⊢[PRAAx] sg e*eqb (pw p e) j ≐ (sg v*eqb (pw p v) j)*eqb e v
      ipra_rw [mark,backMark]
      ipra_ring
    · ipra_branch wrong with [miss]
      have mark := eqb_of_ne miss
      have indexMark := eqb_of_ne wrong
      ipra_rw [mark,indexMark]
      ipra_ring

/-- If the positive prime power lies below the far cutoff, its
exponent occurs in the actual finite valuation sum. -/
theorem exponent_lt (p e N : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (inside : Γ ⊢[PRAAx] lt (pw p e) N) :
    Γ ⊢[PRAAx] lt e (binaryLength N) := by
  refine .orE (lt_or_le e (binaryLength N)) Prf.hyp0 ?_
  ipra_branch outside with [hp,inside]
  have reach := le_trans (binary_length_correct N).andE₁
    (le_trans (pw_le_pw_exp Common.one_le_two outside) (pw_le_pw e hp))
  exact le_lt_absurd _ reach inside

#print axioms delta
#print axioms exponent_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerAddress
