import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovPlaceList

/-! The one-place estimate before identifying the matrices of
the split group. The list may repeat both first and last labels.
The numerical conclusion already includes the volume of the
strict upper blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def placeBody (R : PTm 3) (b V W A : PTm 2) : PTm 2 :=
  let X := var 1
  placeLabel R b V W A (fstT (fstT X)) (sndT (fstT X)) (fstT (sndT X)) (sndT (sndT X)) (var 0)

theorem place_at (R : PTm 3) (b V W A : PTm 2) (p r k t i : PTm n) :
    Γ ⊢[PRAAx] inst2 (placeBody R b V W A) i (args p r k t) ≐ placeLabel R b V W A p r k t i := by
  unfold args
  ipra_eval [placeBody,subst_placeLabel]

theorem place_range (R : PTm 3) (b V W A : PTm 2) (p r k t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] Permutation.rangeAll (placeBody R b V W A) (placeRoom p r k) (args p r k t) := by
  unfold Permutation.rangeAll
  ipra_enter [] with [hp] using [subst_args,subst_placeRoom]
  exact lt_congr (place_at _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) (place_lt _ _ _ _ _ _ _ _ _ _ hp)

theorem count_place (X R Y : PTm 3) (A b h d V W ρ v c : PTm 2) (p r k t B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] placeList X R Y A b h d V W ρ v c p (succ (r+r)+k) (r+r) r t B) :
    let N := succ (r+r)+k
    Γ ⊢[PRAAx] le (pw p (SpreadDualVolume.upper r k)*B) (pw p (N*N)) := by
  intro N
  let i := phpI (placeBody R b V W A) (placeRoom p r k) (args p r k t)
  let j := phpJ (placeBody R b V W A) (placeRoom p r k) (args p r k t)
  ipra_rcases pigeonhole (place_range R b V W A p r k t hp) as ⟨hi,hj,e⟩
  have eq : Γ ⊢[PRAAx] placeLabel R b V W A p r k t i ≐ placeLabel R b V W A p r k t j :=
    (place_at _ _ _ _ _ _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (place_at _ _ _ _ _ _ _ _ _ _))
  refine place_volume _ _ _ _ hp ?_
  ipra_cases (lt_or_le (placeRoom p r k) (pw p (succ (r+r))*B)) as [large,done] with [hp,l,hi,hj,eq]
  · have ij := place_injective X R Y A b h d V W ρ v c p r k t B i j hp l hi (lt_of_le_of_lt hj large) eq
    exact lt_irrefl j _ (lt_congr ij (.eqRefl _) hi)
  · exact done

#print axioms count_place

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
