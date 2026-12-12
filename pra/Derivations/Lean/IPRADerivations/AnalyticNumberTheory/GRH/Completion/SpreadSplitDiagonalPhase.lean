import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDiagonalTrace

/-! A single trace rule on the original tuple determines
every sample. It reads one residue on the support and
returns zero outside. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)
open SpreadKrylov (args subst_args word read_word subst_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero subst_qzero)
open SpreadClassMass (sampleAt subst_sampleAt)
open SpreadKrylov (cut cut_before cut_after subst_cut)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Dilation

def phase (p r k s x : PTm n) :=
  tracePair p (dimension r k) s (chainForm p r k s) (block p r k s (slot p r k s x))

def response (Z : PTm 2) (p r k s z x : PTm n) :=
  cut (slot p r k s x) (pw p (upper r k*s)) (inst2 Z (phase p r k s x) z) qzero

ipra_subst phase
ipra_subst response [pw,subst_ap2]

private theorem at_residue (Z : PTm 2) (z : PTm n) {u v : PTm n} (e : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] inst2 Z u z ≐ inst2 Z v z := by
  ipra_rw [e] using [subst_inst2]

theorem response_change (Z : PTm 2) (p r k s z a x y : PTm n)
    (f : Γ ⊢[PRAAx] field p (dimension r k)) (ha : Γ ⊢[PRAAx] isUnit p a)
    (hx : Γ ⊢[PRAAx] belongs p (dimension r k) s x)
    (e : Γ ⊢[PRAAx] y ≐ forward p (dimension r k) s (diagonal p (dimension r k) s r k a) x) :
    Γ ⊢[PRAAx] response Z p r k s z y ≐
      cut (slot p r k s x) (pw p (upper r k*s)) (inst2 Z (rem (phase p r k s x * a) p) z) qzero := by
  unfold response
  ipra_cases (lt_or_le (slot p r k s x) (pw p (upper r k*s))) as [hit,miss] with [f,ha,hx,e]
  · have b := on_support _ _ _ _ _ _ _ f ha e hit
    refine (cut_before _ _ b.andE₁).eqTrans (Prf.eqTrans ?_ (cut_before _ _ hit).eqSymm)
    have c : _ ⊢[PRAAx] phase p r k s y ≐ rem (phase p r k s x * a) p :=
      scale_trace _ _ _ _ _ _ _ f.andE₁ ha b.andE₂
    exact at_residue Z z c
  · have off := off_support _ _ _ _ _ _ _ f ha hx e miss
    exact (cut_after _ _ off).eqTrans (cut_after _ _ miss).eqSymm

private theorem block_congr (p r k s : PTm n) {u v : PTm n} (e : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] block p r k s u ≐ block p r k s v := by
  ipra_rw [e] using [subst_block]

theorem lookup (p r k s i : PTm n) :
    let N := dimension r k
    let u := normalizedInput p r k s
    let a := inst2 (reverseIndex blockDigits blockReader) i (input p N s u)
    let x := groupWord p N s i
    Γ ⊢[PRAAx] a ≐ slot p r k s x ⋏ inst2 (formCode blockDigits) a u ≐ phase p r k s x := by
  intro N u a x
  let B := chainForm p r k s
  let z := blockParams r k s
  have e := reverse_index (Γ := Γ) blockDigits blockReader p N s (upper r k*s) B z i
  exact .andI e ((form_code blockDigits p N s (upper r k*s) B z a).eqTrans
    (pair_congr p N s (.eqRefl B) (block_congr p r k s e)))

#print axioms response_change
#print axioms lookup

end Dilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
