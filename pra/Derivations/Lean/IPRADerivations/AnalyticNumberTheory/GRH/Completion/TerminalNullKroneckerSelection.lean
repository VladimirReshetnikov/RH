import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerProduct

/-! After scalar multiplication, the coordinate indexed by the chosen
degrees returns the original scalar modulo the requested precision.
Changing even one degree within its box kills the contribution there. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector)
open HeckeColengthResidueUnitSearch (coordinate_vector_at)
open TerminalFillingKronecker (labelRange)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (p D S H J Fs ds A T L Q c : PTm n)
  (hp : Γ ⊢[PRAAx] prime p) (data : Γ ⊢[PRAAx] placeSupport Fs ds A T L Q)
  (hD : Γ ⊢[PRAAx] le (pw p J * pw (succ T) (Q*L)) D)

include hp data hD

theorem block_trace_at (l : PTm n) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (scalarVector (pw p (succ H)) D c (blockTraceProduct p D S H J Fs ds A T L Q)) l ≐
      rem (c * eqb l (kroneckerExponent p J (pw (succ T) L) A Q)) (pw p (succ H)) := by
  ipra_rw [block_trace_product p D S H J Fs ds A T L Q hp data hD] using [subst_scalarVector,subst_entry]
  exact (scalar_vector_at _ _ _ _ _ hl).eqTrans
    (congrAp2 remF (congrMul (.eqRefl _) (coordinate_vector_at _ _ _ hl)) (.eqRefl _))

theorem block_trace_match :
    Γ ⊢[PRAAx] entry (scalarVector (pw p (succ H)) D c (blockTraceProduct p D S H J Fs ds A T L Q))
      (kroneckerExponent p J (pw (succ T) L) A Q) ≐ rem c (pw p (succ H)) := by
  have hl := lt_of_lt_of_le (place_degree_lt p J Fs ds A T L Q
    (le_trans Common.one_le_two hp.andE₁) data) hD
  refine (block_trace_at p D S H J Fs ds A T L Q c hp data hD _ hl).eqTrans ?_
  exact congrAp2 remF ((congrMul (.eqRefl _) (eqb_of_eq (.eqRefl _))).eqTrans (by ipra_ring)) (.eqRefl _)

theorem block_trace_miss (B s : PTm n) (hb : Γ ⊢[PRAAx] labelRange B Q (pw (succ T) L))
    (hs : Γ ⊢[PRAAx] lt s Q) (miss : Γ ⊢[PRAAx] neg (entry B s ≐ entry A s)) :
    Γ ⊢[PRAAx] entry (scalarVector (pw p (succ H)) D c (blockTraceProduct p D S H J Fs ds A T L Q))
      (kroneckerExponent p J (pw (succ T) L) B Q) ≐ zero := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have ha := place_degrees Fs ds A T L Q data
  have e := (pw_pow (Γ := Γ) (succ T) L Q).eqTrans (congrAp2 powF (mul_comm _ _) (.eqRefl _))
  have bound := lt_congr (.eqRefl _) (congrMul (.eqRefl _) e) (kronecker_lt p J _ B Q pos hb)
  have ne : Γ ⊢[PRAAx] neg (kroneckerExponent p J (pw (succ T) L) B Q ≐
      kroneckerExponent p J (pw (succ T) L) A Q) :=
    .impI (.impE miss.wk (kronecker_injective p J _ B A Q s pos.wk hb.wk ha.wk Prf.hyp0 hs.wk))
  refine (block_trace_at p D S H J Fs ds A T L Q c hp data hD _ (lt_of_lt_of_le bound hD)).eqTrans ?_
  exact (congrAp2 remF ((congrMul (.eqRefl _) (eqb_of_ne ne)).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans
    (rem_zero _)

#print axioms block_trace_at
#print axioms block_trace_match
#print axioms block_trace_miss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
