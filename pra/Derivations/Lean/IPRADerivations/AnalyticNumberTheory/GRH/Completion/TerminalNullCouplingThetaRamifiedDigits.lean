import IPRADerivations.Algebra.FiniteSeries.QuadraticDifferential
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedCalibration

/-! # Corrected differential for the ramified parameter

Write ρ = Xᴵ and Ω = (ρ Wᵢ)/p. Replacing the exceptional digit
by V Ω makes the weighted differential integral. At truncation d
the equation needs the calibration only if I < d. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_one select_zero)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthResidueAlgebra (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedOmegaDigits (q p D I R S V d W : PTm n) :=
  let A := monicMul q D R S (generatorPower q D R S I) (entry W I)
  let Ω := quotientVector p D A
  replaceEntry d I W (monicMul q D R S V Ω)
ipra_subst ramifiedOmegaDigits [subst_replaceEntry,subst_monicMul,subst_generatorPower,
  subst_entry,subst_quotientVector]

theorem ramified_digits_initial (q p D I R S V d W : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hI : Γ ⊢[PRAAx] le one I) :
    Γ ⊢[PRAAx] entry (ramifiedOmegaDigits q p D I R S V d W) zero ≐ entry W zero :=
  (replace_entry_at _ _ _ _ _ hd).eqTrans (select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt hI)))

theorem packet_quadratic_generator (q p D I R S U V : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (dim : Γ ⊢[PRAAx] D ≐ I*two) :
    Γ ⊢[PRAAx] monicPower q D R S (generatorPower q D R S I) two ≐ scalarVector q D p U := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨_,hq,_,_,_,hD,hR,_,root,_⟩
  refine (coeff_power_mul q D R S (MonicBasis.basis q D one) I two hq
    (le_trans Common.one_le_two hD) hR).eqSymm.eqTrans ?_
  exact (coeff_power_congr _ _ _ _ (.eqRefl _) dim.eqSymm).eqTrans root

theorem ramified_digits_exceptional (q p D I R S U V d W : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (live : Γ ⊢[PRAAx] lt I d) :
    let A := monicMul q D R S (generatorPower q D R S I) (entry W I)
    let Ω := quotientVector p D A
    let ω := ramifiedOmegaDigits q p D I R S V d W
    Γ ⊢[PRAAx] monicMul q D R S U (entry ω I) ≐ scalarVector q D one Ω := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨_,hq,_,_,_,hD,hR,_,_,inv⟩
  have dim := le_trans Common.one_le_two hD
  refine (product_congr _ _ _ (.eqRefl _) ((replace_entry_at _ _ _ _ _ live).eqTrans
    (select_one _ _ _ (eqb_of_eq (.eqRefl _))))).eqTrans ?_
  refine (Coefficients.coeff_mul_assoc q D R S _ _ _ hq dim hR).eqSymm.eqTrans ?_
  exact (product_congr _ _ _ inv (.eqRefl _)).eqTrans (monic_unit_action _ _ _ _ _ hq dim hR)

theorem ramified_digits_law (p d D R S U V a E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (dim : Γ ⊢[PRAAx] D ≐ pred p * two)
    (dil : Γ ⊢[PRAAx] curveDilation p d D (pred p) R S V a)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (pred p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E)) :
    let q := pw p (d+d)
    let I := pred p
    let W := projectedOmega q D I R S d a E
    Γ ⊢[PRAAx] ramifiedDifferentialLaw q D R S d I (generatorPower q D R S I) W
      (ramifiedOmegaDigits q p D I R S V d W) := by
  let q := pw p (d+d)
  let I := pred p
  have hi := packet.andE₂.andE₂.andE₂.andE₁
  have idx := Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  have root := packet_quadratic_generator _ _ _ _ _ _ _ _ packet dim
  refine quadratic_differential_law _ _ _ _ _ _ _ _ _ hi (.impI ?_)
  have live : (lt I d :: Γ) ⊢[PRAAx] le p d := le_congr idx.eqSymm.wk (.eqRefl _) Prf.hyp0
  have cal := ramified_omega_calibration p d D R S U V a E hp.wk live packet.wk dil.wk he.wk change.wk
  have hq := packet.andE₂.andE₁.wk (ψ := lt I d)
  have info := packet.andE₂.andE₂.andE₂.andE₂.andE₂.wk (ψ := lt I d)
  have hD := le_trans Common.one_le_two info.andE₁
  have hR := info.andE₂.andE₁
  exact quadratic_differential_entry _ _ _ _ _ _ _ _ _ _ hq hD hR root.wk
    info.andE₂.andE₂.andE₂.andE₂ (fun A => monic_unit_action q D R S A hq hD hR) cal.andE₁

#print axioms subst_ramifiedOmegaDigits
#print axioms ramified_digits_initial
#print axioms packet_quadratic_generator
#print axioms ramified_digits_exceptional
#print axioms ramified_digits_law

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
