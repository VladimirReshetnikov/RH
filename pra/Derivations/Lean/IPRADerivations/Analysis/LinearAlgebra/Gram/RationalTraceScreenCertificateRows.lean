import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenCertificates

/-! # Projected indices for every retained row from output congruences -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (count subst_count)
open MomentParameters (rowValues)
open RationalMatrixFamilies
open RationalMatrixFamilies.PairScan (payload subst_payload)
open TraceDiagram (storeOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_of_representatives (d : TraceDiagram 2) (tag X F mask A R L : PTm 2) (b : EntryCongruence 2)
    (M B H m z g t f y v cfg k q p N E a C x : PTm n)
    (h : Γ ⊢[PRAAx] terms X F A R M B m g t f y (q*p) N E a C)
    (pos : Γ ⊢[PRAAx] le one (q*p)) :
    let s := source N m g t f E C y
    let x₀ := pairT cfg (rowValues k f (q*p) N (storeOrder E a C x))
    let u := params M B H m z g t f y v cfg k (q*p) N E a C x
    let K := PairScan.filter false tag (screened X F) mask
    let pair₀ := pair K X (correction K A)
    let G := (diagram d K).g
    let Z := pair₀.motions G
    let J := count K M B (payload H m z s v x₀)
    let c := certificates K X L b (var 0) (Syn.shift u) (Syn.shift s) (Syn.shift q) (Syn.shift p)
    (Γ ⊢[PRAAx] representatives L R mask b M s v g t f N q p) →
    (Γ ⊢[PRAAx] projected Z G J u q c) := by
  intro s x₀ u K pair₀ G Z J c reps
  refine .allI (.impI ?_)
  let bound := lt (var 0) (Syn.shift J)
  have hw : (bound :: Γ.map Fm.shift) ⊢[PRAAx] bound := Prf.hyp0
  have items := h.shift.wk (ψ := bound)
  have good := pos.shift.wk (ψ := bound)
  have allReps := reps.shift.wk (ψ := bound)
  simp only [bound,J,x₀,c,u,s,Fm.shift,Syn.shift,subst_terms,subst_representatives,subst_params,subst_count,
    subst_payload,subst_source,TraceDiagram.subst_storeOrder,rowValues,subst_pairT,
    one,subst_le,PTm.subst_succ,PTm.subst_zero,PTm.subst_mul] at hw items good allReps ⊢
  exact certificates_at d tag X F mask A R L b (var 0)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ items good allReps hw

#print axioms projected_of_representatives

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
