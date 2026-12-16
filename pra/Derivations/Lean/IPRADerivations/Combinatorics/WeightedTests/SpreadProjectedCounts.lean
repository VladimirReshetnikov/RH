import IPRADerivations.Combinatorics.WeightedTests.SpreadFiberFamily
import IPRADerivations.Combinatorics.WeightedTests.SpreadReciprocalTransport
import IPRADerivations.Combinatorics.WeightedTests.SpreadTransferFourth

/-! # Count reciprocal weights by projection

For each label choose a bound R U² on the number of preimages.
The two factors U cost one power of t in the fourth power estimate.
The target moment accounts for the other j + 1 powers. -/

set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag d p label δ : PTm 2} {N M x y t H R C P J j U : PTm n}

theorem mass_scaled (tag V : PTm 2) (N j x y H : PTm n) :
    Γ ⊢[PRAAx] mass tag (scaled V) N j x (pairT H y) ≐ H * mass tag V N j x y := by
  unfold mass
  ipra_sum_lin on N [hi]
  refine (cell_at tag (scaled V) _ _ _ _).eqTrans ?_
  refine (congrMul (.eqRefl _) (scaled_at V _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrMul (.eqRefl _) (cell_at tag V _ _ _ _).eqSymm)
  ipra_ring

def targetMoment (label δ : PTm 2) (M y t H C j : PTm n) :=
  le (pw (H * mass label (reciprocal δ) M j y (pairT M y)) (num 4))
    (pw (C * denominator δ M y) (num 4) * pw t (j + one))

ipra_subst targetMoment

theorem projected_count (proj : Γ ⊢[PRAAx] projects tag d p label δ N M x y)
    (hz : Γ ⊢[PRAAx] le one (denominator δ M y)) (cap : Γ ⊢[PRAAx] le (R * C) P)
    (bound : Γ ⊢[PRAAx] multiplicity p label N M x y j (R * (U * U)))
    (loss : Γ ⊢[PRAAx] le (pw U (num 8)) t)
    (moment : Γ ⊢[PRAAx] targetMoment label δ M y t H C j) :
    Γ ⊢[PRAAx] le (pw (mass tag (scaled (reciprocal d)) N j x (pairT H (pairT N x))) (num 4))
      (scale t j P (denominator d N x)) := by
  ipra_rw [mass_scaled] using [subst_scale]
  unfold targetMoment at moment
  have weight := transport_mass j proj bound
  exact transfer_fourth hz weight loss moment cap

def preimageBound (p label : PTm 2) (N M x y j R t : PTm n) :=
  Fm.ex (multiplicity p label (Syn.shift N) (Syn.shift M) (Syn.shift x) (Syn.shift y)
    (Syn.shift j) (Syn.shift R * (var 0 * var 0)) ⋏ le (pw (var 0) (num 8)) (Syn.shift t))

ipra_subst preimageBound [Syn.shift_subst,Syn.subst_shift]

theorem projected_counts (proj : Γ ⊢[PRAAx] projects tag d p label δ N M x y)
    (hz : Γ ⊢[PRAAx] le one (denominator δ M y)) (cap : Γ ⊢[PRAAx] le (R * C) P)
    (bound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      preimageBound p label (Syn.shift N) (Syn.shift M) (Syn.shift x) (Syn.shift y)
        (var 0) (Syn.shift R) (Syn.shift t)))
    (moment : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      targetMoment label δ (Syn.shift M) (Syn.shift y) (Syn.shift t)
        (Syn.shift H) (Syn.shift C) (var 0))) :
    Γ ⊢[PRAAx] counts tag (scaled (reciprocal d)) N J x (pairT H (pairT N x)) t P
      (denominator d N x) := by
  unfold counts
  ipra_enter [hj] with [proj,hz,cap] using [subst_projects,subst_denominator,subst_mass,subst_scale]
  have m := moment.allOpen.wk.impE hj
  have b := bound.allOpen.wk.impE hj
  unfold preimageBound at b
  ipra_rcases b as ⟨hit⟩ with [proj,hz,cap,m] using [subst_projects,subst_denominator,
    subst_mass,subst_scale,subst_targetMoment,subst_multiplicity,pw,subst_ap2,subst_pairT]
  exact projected_count proj hz cap hit.andE₁ hit.andE₂ m

#print axioms mass_scaled
#print axioms projected_counts

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
