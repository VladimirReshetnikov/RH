import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.FactorClearing
import IPRADerivations.Algebra.FiniteSeries.RationalRootSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaContributionResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedJet

/-! Read an original scalar coefficient in the rescaled variables.

Write d = D t + r. The input is the residue of p^(d+t) times
the original coefficient, multiplied by X^r U^t. This represents
p^d X^d times the original coefficient even when that coefficient
itself has a denominator divisible by p. -/

set_option autoImplicit false
set_option maxHeartbeats 1910000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

export LeanProofs.IPRA.Algebra.FiniteSeries (parameterPart subst_parameterPart degree_factor_split)

export LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (scalar_drop scalar_clearing)

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open WordField (paddedDegree)
open ModularArithmetic (period_of_square)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open LeanProofs.IPRA.Foundations.BlockComplement
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rescaledCoefficient (p D d R S U y : PTm n) :=
  let q := pw p (d+d)
  let X := MonicBasis.basis q D one
  let t := quo d D
  let c := scalarResidue p (d+d) (multiply (natCode (pw p (d+t))) y)
  scalarVector q D c (parameterPart q D R S X U t (rem d D))

/-- For inputs already integral after clearing by p^d, the ordinary
scaled power and the block form compute exactly the same code. -/
theorem rescaled_of_power (p D I d R S U V y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p d)) y)) :
    let q := pw p (d+d)
    let X := MonicBasis.basis q D one
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (d+quo d D))) y) ⋏
      scaledRationalAt p (d+d) D R S X d y ≐ rescaledCoefficient p D d R S U y := by
  intro q X
  have params := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two params.andE₁
  exact scaled_rational_split p (d+d) D R S D X U d (quo d D) (rem d D) y hp
    packet.andE₂.andE₁ hD params.andE₂.andE₁ (div_mod_at (Common.pos_of_one_le hD)).andE₁
    params.andE₂.andE₂.andE₂.andE₁ hi

theorem rescaled_target (p D I d R S U V y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (d+quo d D))) y)) :
    let q := pw p (d+d)
    let X := MonicBasis.basis q D one
    Γ ⊢[PRAAx] monicMul q D R S (degreeFactor q D R S X V D d)
      (rescaledCoefficient p D d R S U y) ≐ target p d D R S y := by
  intro q X
  have hq := packet.andE₂.andE₁
  have pos := le_trans Common.one_le_two hq
  have params := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have hD := le_trans Common.one_le_two params.andE₁
  have eqs := params.andE₂.andE₂.andE₂
  have split := div_mod_at (x := d) (Common.pos_of_one_le hD)
  have parts := degree_factor_split q D R S p D d X U V (quo d D) (rem d D)
    hq hD params.andE₂.andE₁ hD split.andE₁ eqs.andE₁ eqs.andE₂
  have c := scalar_drop p d (quo d D) y hp (block_complement_div_mod D d hD).andE₁ hi
  refine (monic_scalar_right _ _ _ _ _ _ _ pos hD).eqTrans ?_
  refine (scalar_right_congr _ _ _ parts).eqTrans ?_
  exact (scalar_vector_multiply _ _ _ _ _ pos).eqTrans (scalar_residue_congr _ _ _ _ _ pos c.andE₂)

theorem rescaled_read (p D I d L R S U V Y j l y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (d+quo d D))) y))
    (top : Γ ⊢[PRAAx] entry Y (FiniteSeries.wordIndex d L j d) ≐ rescaledCoefficient p D d R S U y) :
    let X := MonicBasis.basis (pw p (d+d)) D one
    Γ ⊢[PRAAx] normalizedRead p D d L D R S X V Y j l ≐ entry (target p d D R S y) l :=
  entry_congr ((product_congr _ _ _ (.eqRefl _) top).eqTrans
    (rescaled_target p D I d R S U V y hp packet hi)) (.eqRefl _)

#print axioms rescaled_of_power
#print axioms rescaled_target
#print axioms rescaled_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
