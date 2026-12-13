import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLibrary

/-! A reproducible address for each integral Gaussian code.
One additional row of addresses gives a single unit weight for
any positive group size. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianTranslatedNonconstant (recode)
open SourceCoefficientReductionIntegerReading (integral integerPos integerNeg
  subst_integral subst_integerPos subst_integerNeg)
open SourceCoefficientReductionSignedScalar (signed_zero signed_one)
open TerminalGeneratorProjection (subst_target)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fitsLiteral (N a : PTm n) :=
  integral a ⋏ le (integerPos a + integerNeg a) N

def pointer (L a : PTm n) := literal L (integerPos a) (integerNeg a)
def unitPointer (L t : PTm n) := literal L (eqb zero t) zero

ipra_subst fitsLiteral [subst_integral,subst_integerPos,subst_integerNeg]
ipra_subst pointer [subst_literal,subst_integerPos,subst_integerNeg]
ipra_subst unitPointer [subst_literal]

variable (F m L N u i : PTm n)

theorem pointer_value (a : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (h : Γ ⊢[PRAAx] fitsLiteral N a) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target
      (get (pool F m (library L m N) u) (pointer L a)) m i ≐ recode a :=
  (literal_value F m L N u i _ _ hi (le_trans (le_add_right _ _) h.andE₂)
    (le_trans (le_add_left _ _) h.andE₂)).eqTrans h.andE₁.eqSymm

theorem unit_value (t : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target
      (get (pool F m (library L m N) u) (unitPointer L t)) m i ≐ delta zero t := by
  unfold unitPointer
  ipra_cases (eq_or_ne zero t) as [e,e] with [hi,hn]
  · ipra_rw [eqb_of_eq e] using [subst_target,subst_get,subst_literal]
    exact (literal_value _ _ _ _ _ _ _ _ hi hn (zero_le _)).eqTrans
      (signed_one.eqTrans (delta_equal _ _ e).eqSymm)
  · ipra_rw [eqb_of_ne e] using [subst_target,subst_get,subst_literal]
    exact (literal_value _ _ _ _ _ _ _ _ hi (zero_le _) (zero_le _)).eqTrans
      (signed_zero.eqTrans (delta_unequal _ _ e).eqSymm)

#print axioms pointer_value
#print axioms unit_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
