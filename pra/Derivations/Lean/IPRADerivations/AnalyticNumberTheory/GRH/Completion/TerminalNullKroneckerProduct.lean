import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerPlace

/-! Multiply the retained determinant traces of all places in one
lifted algebra. The result is a single monomial indexed by the code
of their supported degrees, even for an empty family. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueUnitSearch (coordinateVector)
open Primes (prime)
open private weightedCountsBody from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockTraceAt (p D S H J Fs ds A T L s : PTm n) :=
  let b := succ T
  traceLabelProduct kroneckerBody p D S H (entry Fs s) b (entry ds s) (entry A s)
    (pairT (kroneckerWeight p J b (s*L)) b)

ipra_subst blockTraceAt [subst_traceLabelProduct,subst_kroneckerWeight,subst_entry]

def blockTraceData (p D S H J Fs ds A T L : PTm n) :=
  pairT (pairT (pairT p D) (pairT S H))
    (pairT (pairT J (pairT T L)) (pairT Fs (pairT ds A)))

ipra_subst blockTraceData

def blockTraceBody : PTm 2 :=
  let z := var 1
  let v := fstT (fstT z)
  let w := sndT (fstT z)
  let x := fstT (sndT z)
  let y := sndT (sndT z)
  blockTraceAt (fstT v) (sndT v) (fstT w) (sndT w) (fstT x) (fstT y) (fstT (sndT y))
    (sndT (sndT y)) (fstT (sndT x)) (sndT (sndT x)) (var 0)

def blockTraceProduct (p D S H J Fs ds A T L Q : PTm n) :=
  liftedProduct blockTraceBody p D S H Q (blockTraceData p D S H J Fs ds A T L)

ipra_subst blockTraceProduct [subst_liftedProduct,subst_blockTraceData]

theorem block_trace_body_at (p D S H J Fs ds A T L s : PTm n) :
    Γ ⊢[PRAAx] inst2 blockTraceBody s (blockTraceData p D S H J Fs ds A T L) ≐
      blockTraceAt p D S H J Fs ds A T L s := by
  ipra_eval [blockTraceBody,blockTraceData,subst_blockTraceAt]

theorem block_trace_product (p D S H J Fs ds A T L Q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (data : Γ ⊢[PRAAx] placeSupport Fs ds A T L Q)
    (hD : Γ ⊢[PRAAx] le (pw p J * pw (succ T) (Q*L)) D) :
    Γ ⊢[PRAAx] blockTraceProduct p D S H J Fs ds A T L Q ≐
      coordinateVector D (kroneckerExponent p J (pw (succ T) L) A Q) := by
  have bound := lt_of_lt_of_le (place_degree_lt p J Fs ds A T L Q
    (le_trans Common.one_le_two hp.andE₁) data) hD
  apply lifted_product_monomial blockTraceBody (weightedCountsBody kroneckerBody) p D S H Q _ _ hp bound
  unfold monomialFactors
  ipra_enter [hs] with [hp,hD] using [Fermat.subst_prime,subst_blockTraceData]
  ipra_scope s sh Δ shifting [p,D,S,H,J,Fs,ds,A,T,L,Q]
  have h := data.allOpen.wk.impE hs
  refine (block_trace_body_at p' D' S' H' J' Fs' ds' A' T' L' s).eqTrans ?_
  exact (kronecker_block_trace p' D' S' H' J' Q' s (entry Fs' s) (entry ds' s) T' L' (entry A' s)
    hp hs hD h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂).eqTrans
      (monomial_congr D' (place_weight_at p' J' (succ T') L' A' s).eqSymm)

#print axioms block_trace_body_at
#print axioms block_trace_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
