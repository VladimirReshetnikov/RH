import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBox
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelInstances

/-! The upper tails of the three outer block sums vanish in a generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.BlockedSum (block_body_at offset_block_at)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (volume)
open Primes (prime)

local notation "C" => LeanProofs.IPRA.Foundations.BlockedSum.blockBody

variable {M : PRAModel} {x : M.V}

private theorem block_zero (gen : Generated M x) (f : PTm 2) (X N y : PTm 1)
    (read : ∀ {Γ : List (Fm PTm 1)}, Γ ⊢[PRAAx] X ≐ ap2 (sumF f) N y)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x → (inst2 f i y ≐ zero) ∈ theory M x) :
    (X ≐ zero) ∈ theory M x := by
  have terms : Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift y) ≐ zero)
      ∈ theory M x := by
    rw [all_iff gen]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,PTm.subst_zero,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact h
  have ctx := prepend terms (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (read.eqTrans (sum_zero_of_bounded _ _ _ (item ctx 0)))

variable (a : FamilyNetwork 1) (b D d F R S X V W Λ j l : PTm 1) (gen : Generated M x)

include gen

private theorem labels_zero (L J E : PTm 1)
    (hJ : lt J (span d d) ∈ theory M x) (hE : lt E (span a.r d) ∈ theory M x)
    (bad : ∀ z : PTm 1, lt z (span d (volume a.Q b a.m)) ∈ theory M x →
      neg (valid a.p a.r d (volume a.Q b a.m) a.edges L E J z) ∈ theory M x) :
    let f := boxBody a b D d F R S X V W Λ j l
    let y := pairT j (var 0)
    let w := span d (volume a.Q b a.m)
    let e := span a.r d
    let u := span d d
    (inst2 (offB (C f)) E (pairT (e*(u*L+J)) (pairT w y)) ≐ zero) ∈ theory M x := by
  intro f y w e u
  refine block_zero gen _ _ _ _ (fun {_} => offset_block_at f w y (e*(u*L+J)) E) ?_
  intro z hz
  have ctx := prepend hE (prepend hJ (prepend hz (prepend (bad z hz)
    (by simp [Uses] : Uses (theory M x) []))))
  exact close (maximal M x) ctx ((inst2_offB_pair _ _ _ _).eqTrans
    (summand_tag_off a b D d F R S X V W Λ j l L E J z
      (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3)))

private theorem powers_zero (L J : PTm 1) (hJ : lt J (span d d) ∈ theory M x)
    (bad : ∀ E z : PTm 1, lt E (span a.r d) ∈ theory M x →
      lt z (span d (volume a.Q b a.m)) ∈ theory M x →
      neg (valid a.p a.r d (volume a.Q b a.m) a.edges L E J z) ∈ theory M x) :
    let f := boxBody a b D d F R S X V W Λ j l
    let y := pairT j (var 0)
    let w := span d (volume a.Q b a.m)
    let e := span a.r d
    let u := span d d
    (inst2 (offB (C (C f))) J (pairT (u*L) (pairT e (pairT w y))) ≐ zero) ∈ theory M x := by
  intro f y w e u
  refine block_zero gen _ _ _ _ (fun {_} => offset_block_at (C f) e (pairT w y) (u*L) J) ?_
  intro E hE
  exact labels_zero a b D d F R S X V W Λ j l gen L J E hJ hE (fun z => bad E z hE)

theorem box_labels_tail (L J E : PTm 1)
    (hJ : lt J (span d d) ∈ theory M x) (hE : lt E (span a.r d) ∈ theory M x)
    (high : le (pw a.r L) E ∈ theory M x) :
    let f := boxBody a b D d F R S X V W Λ j l
    let y := pairT j (var 0)
    let w := span d (volume a.Q b a.m)
    let e := span a.r d
    let u := span d d
    (inst2 (offB (C f)) E (pairT (e*(u*L+J)) (pairT w y)) ≐ zero) ∈ theory M x := by
  refine labels_zero a b D d F R S X V W Λ j l gen L J E hJ hE ?_
  intro z _hz
  have ctx := prepend high (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (.impI (le_lt_absurd _ (item ctx 0).wk Prf.hyp0.andE₁))

theorem box_powers_tail (L J : PTm 1)
    (hJ : lt J (span d d) ∈ theory M x) (high : le (pw d L) J ∈ theory M x) :
    let f := boxBody a b D d F R S X V W Λ j l
    let y := pairT j (var 0)
    let w := span d (volume a.Q b a.m)
    let e := span a.r d
    let u := span d d
    (inst2 (offB (C (C f))) J (pairT (u*L) (pairT e (pairT w y))) ≐ zero) ∈ theory M x := by
  refine powers_zero a b D d F R S X V W Λ j l gen L J hJ ?_
  intro E z _hE _hz
  have ctx := prepend high (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (.impI (le_lt_absurd _ (item ctx 0).wk Prf.hyp0.andE₂.andE₁))

theorem box_length_tail (hp : prime a.p ∈ theory M x) (L : PTm 1)
    (high : le (succ (quo d two)) L ∈ theory M x) :
    let f := boxBody a b D d F R S X V W Λ j l
    let y := pairT j (var 0)
    let w := span d (volume a.Q b a.m)
    let e := span a.r d
    let u := span d d
    (inst2 (C (C (C f))) L (pairT u (pairT e (pairT w y))) ≐ zero) ∈ theory M x := by
  intro f y w e u
  refine block_zero gen _ _ _ _ (fun {_} => block_body_at (C (C f)) u (pairT e (pairT w y)) L) ?_
  intro J hJ
  refine powers_zero a b D d F R S X V W Λ j l gen L J hJ ?_
  intro E z _hE _hz
  have ctx := prepend hp (prepend high (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (.impI (le_lt_absurd _
    (valid_half _ _ _ _ _ _ _ _ _ (item ctx 0).wk .hyp0) (item ctx 1).wk))

#print axioms box_labels_tail
#print axioms box_powers_tail
#print axioms box_length_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
