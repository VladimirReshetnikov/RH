import IPRADerivations.Algebra.FiniteSeries.MonicShiftBasis
import IPRADerivations.Algebra.PolynomialWords.BinomialProjection

/-! # A monic relation whose low coefficients vanish modulo p -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open MonicProjection (lowZero subst_lowZero low_signed_powers)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (base_divides_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def generatorPower (q D R S i : PTm n) := coeffPower q D R S (basis q D one) i
omit [Coefficients] in
ipra_subst generatorPower [subst_coeffPower,subst_basis]

/-- The common hypotheses for projection and divisibility by X^I. -/
def parameterPacket (Q p D I R S U V : PTm n) :=
  le two p ⋏ le two Q ⋏ dvd p Q ⋏ le one I ⋏ le I D ⋏ le two D ⋏
    lt R (pw Q D) ⋏ lowZero p Q I R ⋏
    generatorPower Q D R S D ≐ coeffScale Q D p U ⋏
    coeffMul Q D R S U V ≐ coeffUnit Q D R S
omit [Coefficients] in
ipra_subst parameterPacket [dvd,subst_lowZero,subst_generatorPower,
  subst_coeffScale,subst_coeffMul,subst_coeffUnit]



theorem packet_of_parameter (p k D I R S U : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] le one I) (hI : Γ ⊢[PRAAx] le I D) (hD : Γ ⊢[PRAAx] le two D)
    (low : Γ ⊢[PRAAx] lowZero p (pw p k) I R)
    (data : let Q := pw p k
      Γ ⊢[PRAAx] le one D ⋏ lt R (pw Q D) ⋏
        generatorPower Q D R S D ≐ coeffScale Q D p U ⋏
        coeffMul Q D R S U U ≐ coeffUnit Q D R S) :
    Γ ⊢[PRAAx] parameterPacket (pw p k) p D I R S U U := by
  have hQ := le_trans hp (le_base_pw hk)
  refine .andI hp (.andI hQ (.andI (base_divides_power _ _ hp hk) ?_))
  refine .andI hi (.andI hI (.andI hD ?_))
  exact .andI data.andE₂.andE₁ (.andI low data.andE₂.andE₂)

/-- The binomial relation X^D = p at arbitrary width D. -/
theorem positive_packet [MonicCoefficients] [CoordinateCoefficients] (p d D S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le two D) :
    let Q := pw p (d+d)
    let R := rootOf Q p
    let U := coeffUnit Q D R S
    Γ ⊢[PRAAx] parameterPacket Q p D D R S U U := by
  intro Q R U
  have hk := le_trans hd (le_add_right d d)
  exact packet_of_parameter p (d+d) D D R S U hp hk (le_trans Common.one_le_two hD) (le_refl D) hD
    (low_signed_powers p (d+d) D hp hk).andE₁ (parameter p d D S hp hd hD)

#print axioms packet_of_parameter
#print axioms positive_packet

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
