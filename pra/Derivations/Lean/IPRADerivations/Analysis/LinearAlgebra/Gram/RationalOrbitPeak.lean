import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProgramNorms

/-! # The two branches of the local size estimate

At equality use the leading minor. The discriminant estimate is
needed only when the term strictly dominates the scaled minor. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow

open_ipra
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_left maximum_right maximum_le)
open RationalMatrixFamilies (PairData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B P : PTm n}

def localGauge (r : PairRow n) (x : Cut n) (u : PTm n) :=
  pw (pw r.M (two*x.rank*r.f)*u) r.k

theorem gauge_pos (r : PairRow n) (x : Cut n)
    (hp : Γ ⊢[PRAAx] le one P) (hm : Γ ⊢[PRAAx] le one r.M)
    (hn : Γ ⊢[PRAAx] le one r.N) (hx : Γ ⊢[PRAAx] le one x.minor) :
    Γ ⊢[PRAAx] le one (P*r.localGauge x (x.maximum r.N r.f)) := by
  have pos := le_trans (Common.one_le_mul _ _ (pw_one_le hn r.f) hx) (maximum_right x.term _)
  exact Common.one_le_mul _ _ hp (pw_one_le (Common.one_le_mul _ _ (pw_one_le hm _) pos) _)

theorem peak_price (r : PairRow n) (x : Cut n)
    (top : Γ ⊢[PRAAx] lt (pw r.N r.f*x.minor) x.term ⟶ le (r.localGauge x x.term*A) B)
    (minor : Γ ⊢[PRAAx] le x.term (pw r.N r.f*x.minor) ⟶
      le (r.localGauge x (pw r.N r.f*x.minor)*A) B) :
    Γ ⊢[PRAAx] le (r.localGauge x (x.maximum r.N r.f)*A) B := by
  ipra_rcases lt_or_le (pw r.N r.f*x.minor) x.term as h | h with [top,minor]
  · have eq := le_antisymm (maximum_le (le_refl _) (le_of_lt h)) (maximum_left _ _)
    unfold localGauge
    ipra_rw [show _ ⊢[PRAAx] x.maximum r.N r.f ≐ x.term from eq]
    exact top.impE h
  have eq := le_antisymm (maximum_le h (le_refl _)) (maximum_right _ _)
  unfold localGauge
  ipra_rw [show _ ⊢[PRAAx] x.maximum r.N r.f ≐ pw r.N r.f*x.minor from eq]
  exact minor.impE h

#print axioms gauge_pos
#print axioms peak_price

end LeanProofs.IPRA.Analysis.PairedDiscriminants.PairRow
