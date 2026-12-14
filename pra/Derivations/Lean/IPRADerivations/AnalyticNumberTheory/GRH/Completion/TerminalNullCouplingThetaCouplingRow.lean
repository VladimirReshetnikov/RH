import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCouplingAtom

/-! Sum over the routed edges for one fixed Frobenius power. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def xiWordData (p d Q b m E T Λ q F r : PTm n) :=
  pairT (pairT (pairT p d) (pairT Q (pairT b m)))
    (pairT (pairT E T) (pairT (pairT Λ r) (pairT q F)))
ipra_subst xiWordData

def xiEdgeBody : PTm 2 :=
  let j := fstT (var 1)
  let data := sndT (var 1)
  let a := fstT (fstT data)
  let u := sndT (fstT data)
  let g := fstT (sndT data)
  let c := sndT (sndT data)
  let f := sndT c
  let i := var 0
  couplingAtom (fstT a) (sndT a) (fstT u) (fstT (sndT u)) (sndT (sndT u))
    (entry (sndT g) i) (entry (fstT g) i) j (fstT f) (sndT f) (entry (entry (fstT (fstT c)) i) j)

theorem xi_edge_at (p d Q b m E T Λ q F r j i : PTm n) :
    Γ ⊢[PRAAx] inst2 xiEdgeBody i (pairT j (xiWordData p d Q b m E T Λ q F r)) ≐
      couplingAtom p d Q b m (entry T i) (entry E i) j q F (entry (entry Λ i) j) := by
  ipra_eval [xiEdgeBody,xiWordData,subst_couplingAtom,subst_entry]

def xiWordRow (p d Q b m E T Λ q F r j : PTm n) :=
  jetSum xiEdgeBody q F (FiniteSeries.wordBlock d (volume Q b m)) r
    (pairT j (xiWordData p d Q b m E T Λ q F r))
ipra_subst xiWordRow [subst_jetSum,subst_wordBlock,subst_volume,subst_xiWordData]

theorem xi_word_row_low (p d Q b m E T B Λ q F r j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] routes T B Q r) :
    Γ ⊢[PRAAx] wordLow d (volume Q b m) q F (xiWordRow p d Q b m E T Λ q F r j) two := by
  refine word_low_sum _ _ _ _ _ _ _ _ ?_
  unfold wordFamilyLow
  ipra_enter [hi] with [hp,perm] using
    [subst_prime,subst_routes,subst_wordLow,subst_volume,subst_xiWordData,subst_inst2]
  ipra_rw [xi_edge_at] using [subst_wordLow]
  exact coupling_atom_low _ _ _ _ _ _ _ _ _ _ _ _ hp (route_at _ _ _ _ _ perm hi).andE₁

#print axioms xi_edge_at
#print axioms xi_word_row_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
