import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkPower

/-! Only addresses whose decoded digits have the requested total degree
can be live anywhere in the target block. Thus the degree mask is redundant. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open GaussianRationalHorner (qzero)
open GaussianRationalMonicReconstruction (spike spike_hit spike_miss)
open MinorSubst (degreeWord subst_degreeWord digitTotal radix_width)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem live_read (P J d U i : PTm n) (hp : Γ ⊢[PRAAx] support P J d U)
    (hi : Γ ⊢[PRAAx] lt i (stride d (pw (succ d) U)))
    (live : Γ ⊢[PRAAx] neg (exponentCoefficient P J (readIndex d U i) ≐ qzero)) :
    Γ ⊢[PRAAx] lt i (pw (succ d) U) ⋏ degreeWord d U i d := by
  have h : Γ ⊢[PRAAx] lt (readIndex d U i) (cutoff d U) := block_lt _ _ _ _ _ _ hi (le_refl _)
  have eq : Γ ⊢[PRAAx] readIndex d U i ≐ stride d (pw (succ d) U)*d+i := by
    unfold readIndex address
    ipra_ring
  have div : Γ ⊢[PRAAx] level d U (readIndex d U i) ≐ d ⋏ payload d U (readIndex d U i) ≐ i :=
    div_mod_unique_at (Common.pos_of_one_le (Common.one_le_succ _)) eq hi
  have word := (regular_bounds _ _ _ (support_at _ _ _ _ _ hp live) h).andE₂
  ipra_rw [div.andE₁,div.andE₂] at word using [subst_degreeWord]
  exact word

theorem read_tail (P J d U i : PTm n) (hp : Γ ⊢[PRAAx] support P J d U)
    (hi : Γ ⊢[PRAAx] lt i (stride d (pw (succ d) U))) (out : Γ ⊢[PRAAx] le (pw (succ d) U) i) :
    Γ ⊢[PRAAx] exponentCoefficient P J (readIndex d U i) ≐ qzero := by
  ipra_cases (eq_or_ne (exponentCoefficient P J (readIndex d U i)) qzero) as [z,live]
    with [hp,hi,out]
  · exact z
  have h := live_read _ _ _ _ _ hp hi live
  exact .botE _ (lt_irrefl _ _ (lt_of_lt_of_le h.andE₁ out))

theorem read_off_degree (P J d U i : PTm n) (hp : Γ ⊢[PRAAx] support P J d U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) (off : Γ ⊢[PRAAx] neg (digitTotal (succ d) U i ≐ d)) :
    Γ ⊢[PRAAx] exponentCoefficient P J (readIndex d U i) ≐ qzero := by
  ipra_cases (eq_or_ne (exponentCoefficient P J (readIndex d U i)) qzero) as [z,live]
    with [hp,hi,off]
  · exact z
  exact .botE _ (off.impE (live_read _ _ _ _ _ hp (lt_of_lt_of_le hi (radix_width _ _))
    live).andE₂.andE₂)

theorem read_mask (P J d U i : PTm n) (hp : Γ ⊢[PRAAx] support P J d U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) :
    let c := exponentCoefficient P J (readIndex d U i)
    Γ ⊢[PRAAx] spike d c (digitTotal (succ d) U i) ≐ c := by
  intro c
  ipra_cases (eq_or_ne (digitTotal (succ d) U i) d) as [hit,miss] with [hp,hi]
  · exact spike_hit _ _ _ hit
  · exact (spike_miss _ _ _ miss).eqTrans (read_off_degree _ _ _ _ _ hp hi miss).eqSymm

#print axioms live_read
#print axioms read_tail
#print axioms read_off_degree
#print axioms read_mask

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
