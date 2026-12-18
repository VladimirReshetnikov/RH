import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTable
import IPRADerivations.Foundations.SignedWeightedColumns

/-! # Unsigned mass of a signed prime table

Addition of signed programs preserves both parts, including opposite
contributions at the same prime. Thus the mass of a component is
bounded by the mass of the combined table even after summing columns.
-/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight

open_ipra
open TerminalCorrectedGain (net)
open TerminalGainCopies (copies)
open TerminalGainFold (weighted)
open TerminalEmbeddingMean (total)
open TerminalEmbeddingSource (fees fees_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem size_neg (A : ZB) (N x : PTm n) :
    Γ ⊢[PRAAx] size (-A) N x ≐ size A N x :=
  add_comm _ _

theorem size_add (A B : ZB) (N x : PTm n) :
    Γ ⊢[PRAAx] size (A+B) N x ≐ size A N x + size B N x := by
  unfold size ZB.sum weighted
  ipra_sum_lin on N [hi]
  change _ ⊢[PRAAx] inst2 (addBody A.neg B.neg) _ _ * _ + inst2 (addBody A.pos B.pos) _ _ * _ ≐ _
  rw [inst2_addBody,inst2_addBody]
  ipra_ring

theorem size_net (A B : ZB) (c : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] size (net A B c) N x ≐ size (copies A c) N x + size B N x :=
  (size_add _ _ N x).eqTrans (congrAdd (.eqRefl _) (size_neg _ N x))

private theorem component_add (f g w : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (addBody f g*w)) m x ≐ ap2 (sumF (f*w)) m x + ap2 (sumF (g*w)) m x := by
  ipra_sum_lin on m [hi]
  ipra_ring

private theorem fees_add_at (A B : ZB) (w : PTm 2) (m : PTm 1) (p x : PTm n) :
    let f := (fees (A+B) w m).val p x
    let g := (fees A w m).val p x
    let h := (fees B w m).val p x
    Γ ⊢[PRAAx] f.neg ≐ g.neg+h.neg ⋏ f.pos ≐ g.pos+h.pos := by
  simp only [fees_at,total,weighted,ZB.sum]
  exact .andI (component_add A.neg B.neg _ _ _) (component_add A.pos B.pos _ _ _)

theorem size_fees_add (A B : ZB) (w : PTm 2) (m : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] size (fees (A+B) w m) N x ≐ size (fees A w m) N x+size (fees B w m) N x := by
  unfold size ZB.sum weighted
  ipra_sum_lin on N [hi]
  ipra_scope p sh Δ shifting [x]
  have h := fees_add_at (Γ := Δ) A B w m p x'
  dsimp only [ZB.val] at h
  refine (congrAdd (congrMul h.andE₁ (.eqRefl _)) (congrMul h.andE₂ (.eqRefl _))).eqTrans ?_
  dsimp only [p,x',Syn.shift]
  ipra_ring

theorem size_fees_le (A B : ZB) (w : PTm 2) (m : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] le (size (fees B w m) N x) (size (fees (A+B) w m) N x) :=
  le_congr (.eqRefl _) (size_fees_add A B w m N x).eqSymm (le_add_left _ _)

#print axioms size_add
#print axioms size_net
#print axioms size_fees_add
#print axioms size_fees_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight
