import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleSchur
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionReplay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialJet

/-! Compare one surviving residue with a rational jet by cross multiplication.
Only the reduced denominator of the jet has to be a unit. The multiplier W
may be divisible by p and contributes its full valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (gauss)
open RationalNormalForm (absolute_scale_right denominator_positive)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeCongruence (modulus_coprime_of_prime_power)
open TerminalJetDivisibility (degreeExponent)
open SpreadCodedPAdicIntegrality (sDivisible)
open Valuation (val)
open private dvd_zabs_add from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matchesJet (p H W z y : PTm n) : Fm PTm n :=
  dvd (pw p (succ H)) (zabs (ZT.ofNat (denominatorOf y*z) - numeratorOf y*ZT.ofNat W))

theorem matches_vanish (p H W z y e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (hy : Γ ⊢[PRAAx] sDivisible p e y) (enough : Γ ⊢[PRAAx] le (succ H) (e+val p W))
    (eq : Γ ⊢[PRAAx] matchesJet p H W z y) :
    Γ ⊢[PRAAx] rem z (pw p (succ H)) ≐ zero := by
  let q := pw p (succ H)
  let a := numeratorOf y*ZT.ofNat W
  let b := ZT.ofNat (denominatorOf y*z)
  have pos := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H))
  have ha : Γ ⊢[PRAAx] dvd q (zabs a) := dvd_congr (absolute_scale_right _ _).eqSymm
    (denominator_residue _ _ _ _ _ hp hW hy.andE₂ enough)
  have cancel : ZT.toZ Γ (b - a + a) = ZT.toZ Γ b := by rw [ZT.toZ_add, ZT.toZ_sub, sub_add_cancel]
  have hb := dvd_congr (zabs_congr cancel) (dvd_zabs_add pos eq ha)
  exact gauss pos (modulus_coprime_of_prime_power _ q _ _ hp (.eqRefl _) (denominator_positive y) hy.andE₁)
    (dvd_congr (zabs_ofNat _) hb)

theorem rational_order (p H W z y d cost b N L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (hy : Γ ⊢[PRAAx] sDivisible p (degreeExponent p L N b) y)
    (hd : Γ ⊢[PRAAx] le d b) (hc : Γ ⊢[PRAAx] le (N*L) cost)
    (eq : Γ ⊢[PRAAx] matchesJet p H W z y)
    (live : Γ ⊢[PRAAx] neg (rem z (pw p (succ H)) ≐ zero)) :
    Γ ⊢[PRAAx] le (d+monus p one*val p W) (monus p one*(H+cost)) := by
  ipra_cases (lt_or_le (monus p one*(H+cost)) (d+monus p one*val p W)) as [low,done]
    with [hp,hW,hy,hd,hc,eq,live]
  · exact .botE _ (live.impE (matches_vanish p H W z y _ hp hW hy
      (lower_deficit p H _ d cost b N L hp hd hc low) eq))
  exact done

#print axioms matches_vanish
#print axioms rational_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
