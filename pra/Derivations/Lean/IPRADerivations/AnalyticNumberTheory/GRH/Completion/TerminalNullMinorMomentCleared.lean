import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendLive

/-! Multiplying an adjusted grid column by its determinant mass
clears the normalization. For an admissible exponent the result is the
natural multiple of one twisted coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalFiniteFubini (column)
open TerminalJetChain (first)
open MinorLift (transform adjust adjust_mul)
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (degreeCounts)
open HeckeColengthResidueUnitSearch (coordinateVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)

def clearedColumn (T P k l c b j : PTm 1) (E : PTm 2) :=
  let W := Blend.coefficients a T P k l c
  let B := Blend.powers a.Q (Blend.side a) b E
  multiply (Blend.mass a T) (column (first W B) j (Blend.size a) (var 0))

theorem clear_column (T P k l c b j : PTm 1) (E : PTm 2) (nz : Δ ⊢[PRAAx] nonzero (Blend.mass a T)) :
    Δ ⊢[PRAAx] clearedColumn a T P k l c b j E ≐ multiply (natCode c)
      (fstT (moment (transform a (succ P) k l) a.degree a.Q (Blend.side a) b (inst2 E j (var 0)))) := by
  have eq := Blend.power_column (Γ := Δ) (transform a (succ P) k l) a.degree a.Q
    (Blend.side a) b (adjust c (Blend.mass a T)) E j (var 0)
  simp only [slot_inst] at eq
  unfold clearedColumn
  refine (multiply_congr (.eqRefl (Blend.mass a T)) eq).eqTrans ((multiply_associative _ _ _).eqSymm.eqTrans ?_)
  exact multiply_congr ((multiply_commutative _ _).eqTrans (adjust_mul c _ nz)) (.eqRefl _)

theorem cleared_value (T P k l c b j : PTm 1) (E : PTm 2)
    (hp : Δ ⊢[PRAAx] prime a.p) (nz : Δ ⊢[PRAAx] nonzero (Blend.mass a T))
    (h : Δ ⊢[PRAAx] labelRange (degreeCounts b (inst2 E j (var 0)) a.Q) a.Q (pw a.p a.spacing)) :
    let i := bandIndex a.p a.J a.spacing (degreeCounts b (inst2 E j (var 0)) a.Q) a.Q
    Δ ⊢[PRAAx] clearedColumn a T P k l c b j E ≐ natCode (c * entry
      (liftMul a.p a.degree a.S (succ P) (a.commonFactor (succ P) k) (coordinateVector a.degree i)) l) :=
  (clear_column a T P k l c b j E nz).eqTrans
    ((multiply_congr (.eqRefl _) ((congrFst (network_value a (succ P) k l b _ hp h)).eqTrans
      (natural_real _))).eqTrans (natCode_multiply _ _))

#print axioms clear_column
#print axioms cleared_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
