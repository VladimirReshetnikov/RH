import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceTerms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingContractionSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceLive

/-! Transfer the coefficient estimate to the projected pairing of the source functional at any full-degree output. -/

set_option autoImplicit false
set_option maxHeartbeats 1940000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (degreeWord volume subst_volume)
open TerminalFillingKronecker (labelRange)
open TerminalJetExponential (scales)
open ReplayLinear (needed extend)
open LiftDual (sumSource pairing)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_terms_integral {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1) (s : SourceTerms)
    (H b D I C d J l j : PTm 1) (G : PTm 2) (B : PTm 3)
    (hp : Δ ⊢[PRAAx] prime a.p) (hl : Δ ⊢[PRAAx] lt l a.degree)
    (deg : Δ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j (slotCount a.Q b)) (slotCount a.Q b) ≐ d)
    (high : Δ ⊢[PRAAx] le d (succ H))
    (hI : Δ ⊢[PRAAx] le I D) (sc : Δ ⊢[PRAAx] scales a.p D I C)
    (hb : Δ ⊢[PRAAx] le b a.N)
    (perm : Δ ⊢[PRAAx] a.permutation) (lim : Δ ⊢[PRAAx] a.limited)
    (ok : Δ ⊢[PRAAx] s.admissible a b d)
    (src : Δ ⊢[PRAAx] s.represents a b D d J G)
    (col : Δ ⊢[PRAAx] s.matchesColumn a H b d J j l B) :
    let U := volume a.Q b a.m
    Δ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (LiftDual.pairing d U j G B J (var 0) l)) := by
  intro U
  refine pairing_integral_of_contractions d U j s.size G (s.weights a.p D d)
    s.coefficients B J a.p (var 0) l (needed a b D I d j) hp src ?_
  rw [slot_inst,source_index]
  ipra_enter [ht] with [hp,hl,deg,high,hI,sc,hb,perm,lim] using
    [totalDegree,subst_degreeCounts,subst_prime,subst_network_degree,subst_slotCount,TerminalJetExponential.subst_scales,
     FamilyNetwork.permutation,subst_routes,FamilyNetwork.limited,subst_boundedEdges,
     subst_natCode,subst_needed,pw]
  have e := ok.allOpen.wk.impE ht
  exact live_residue_integral (ReplayLinear.extend a) (Syn.shift H) (Syn.shift b) (Syn.shift D)
    (Syn.shift I) (Syn.shift C) (Syn.shift d) s.edges s.powers s.length s.degree s.scalar s.prefactor
    (Syn.shift l) (Syn.shift j) _ hp hl deg e.andE₁ e.andE₂.andE₁ high hI sc hb
    perm lim e.andE₂.andE₂.andE₁ e.andE₂.andE₂.andE₂ (col.allOpen.wk.impE ht)

#print axioms source_terms_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
