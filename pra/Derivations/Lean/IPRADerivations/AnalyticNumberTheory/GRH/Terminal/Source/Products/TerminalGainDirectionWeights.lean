import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainDirectionCount
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainDirectionKernel

/-! Sum a function of the actual near and far place weights over the
full unit catalogue. The identity applies to the logarithm and jet rows. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainDirectionWeights

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot)
open TerminalOriginalPrimeGain (selected)
open TerminalOriginalPrimeGainSum (unitMask subst_selected)
open TerminalGainPlaceMembership (distinct)
open TerminalGainSelectedCount (members)
open PrimeRemainderPlaceWeights (placeWeight offWeight subst_placeWeight subst_offWeight)
open private weight_selected weight_unselected from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainDirectionKernel

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def data (Q places x N b z : PTm n) :=
  pairT (pairT places Q) (pairT (pairT x N) (pairT b z))

ipra_subst data

private def value (f : PTm 2) (Q places x N b τ z : PTm n) :=
  inst2 totBody τ Q*inst2 f (placeWeight (selected places τ) x N b) z

ipra_subst value [subst_inst2,subst_placeWeight,subst_selected]

private def readValue (f : PTm 2) (τ w : PTm n) :=
  let context := fstT w
  let scale := fstT (sndT w)
  let rest := sndT (sndT w)
  value f (sndT context) (fstT context) (fstT scale) (sndT scale) (fstT rest) τ (sndT rest)

ipra_subst readValue [subst_value]

def body (f : PTm 2) : PTm 2 := readValue f (var 0) (var 1)

private theorem body_at (f : PTm 2) (Q places x N b τ z : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f) τ (data Q places x N b z) ≐ value f Q places x N b τ z := by
  ipra_eval [body,subst_readValue]
  dsimp only [readValue,data]
  ipra_pair_simp

private theorem row (f : PTm 2) (Q places x N b τ z : PTm n) :
    let w := offWeight x N b
    let bit := selected places τ
    let u := inst2 totBody τ Q
    Γ ⊢[PRAAx] value f Q places x N b τ z+inst2 f w z*(u*bit) ≐
      inst2 f w z*u+inst2 f b z*(u*bit) := by
  intro w bit u
  have cases : Γ ⊢[PRAAx] bit ≐ zero ⋎ bit ≐ one := Common.sg_zero_or_one _
  refine .orE cases ?_ ?_
  · ipra_branch absent
    have weight := weight_unselected bit x N b absent
    change _ ⊢[PRAAx] u*inst2 f (placeWeight bit x N b) z+inst2 f w z*(u*bit) ≐ _
    ipra_rw* [weight,absent]
    ipra_ring
  · ipra_branch present
    have weight := weight_selected bit x N b present
    change _ ⊢[PRAAx] u*inst2 f (placeWeight bit x N b) z+inst2 f w z*(u*bit) ≐ _
    ipra_rw* [weight,present]
    ipra_ring

private theorem prefix_balance (f : PTm 2) (Q places x N b z L : PTm n) :
    let w := offWeight x N b
    let A := ap2 (sumF (body f)) L (data Q places x N b z)
    let U := ap2 (sumF totBody) L Q
    let C := ap2 (sumF TerminalGainDirectionCount.body) L (pairT places Q)
    Γ ⊢[PRAAx] A+inst2 f w z*C ≐ inst2 f w z*U+inst2 f b z*C := by
  intro w A U C
  dsimp only [A,U,C]
  ipra_sum_lin on L [_inside] using [w,subst_data,subst_offWeight,subst_inst2,subst_ap2,subst_pairT,
    Syn.subst_inst_shift,subst_repl_shift]
  let sh (t : PTm n) := Syn.shift t
  let τ : PTm (n+1) := var 0
  let Δ := lt (var 0) (Syn.shift L)::Γ.map Fm.shift
  have v := body_at (Γ := Δ) f (sh Q) (sh places) (sh x) (sh N) (sh b) τ (sh z)
  have c := TerminalGainDirectionCount.body_at (Γ := Δ) (sh places) (sh Q) τ
  unfold unitMask at c
  rw [← inst2_tot] at c
  exact (congrAdd v (congrMul (.eqRefl _) c)).eqTrans
    ((row f (sh Q) (sh places) (sh x) (sh N) (sh b) τ (sh z)).eqTrans
      (congrAdd (.eqRefl _) (congrMul (.eqRefl _) c.eqSymm)))

/-- Split the full place sum into one contribution for every place,
with the weight changed at each selected place exactly once. -/
theorem total (f : PTm 2) (q Q places x N b z : PTm n)
    (inj : Γ ⊢[PRAAx] distinct places) (chosen : Γ ⊢[PRAAx] members q Q places) :
    let w := offWeight x N b
    let A := ap2 (sumF (body f)) Q (data Q places x N b z)
    Γ ⊢[PRAAx] A+inst2 f w z*length places ≐ inst2 f w z*phi Q+inst2 f b z*length places := by
  intro w A
  have count := TerminalGainDirectionCount.selected_count q Q places inj chosen
  have bal := prefix_balance (Γ := Γ) f Q places x N b z Q
  exact (congrAdd (.eqRefl _) (congrMul (.eqRefl _) count.eqSymm)).eqTrans
    (bal.eqTrans (congrAdd (.eqRefl _) (congrMul (.eqRefl _) count)))

#print axioms total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainDirectionWeights
