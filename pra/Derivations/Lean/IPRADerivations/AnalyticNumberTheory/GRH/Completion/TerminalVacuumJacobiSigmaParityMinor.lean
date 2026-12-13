import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityWaves

/-! The alternating product of two Gaussian columns satisfies the four-point Plücker identity with independent clocks at each entry. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityMinor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm)
open GaussianNameRingLaws (negativeF negativeData negative_fast)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minorF (f g : PR 2) := addF (multiplyF f g) (negativeF (multiplyF f g))
def minor (f g : PR 2) (a b c d : PTm n) :=
  addData (multiplyData f g a d) (negativeData (multiplyData f g c b))

theorem regular (f g : PR 2) (a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN g b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN g d) :
    Γ ⊢[PRAAx] pointCN (minorF f g) (minor f g a b c d) :=
  add_fast _ _ _ _ (multiply_fast _ _ _ _ ha hd)
    (negative_fast _ _ (multiply_fast _ _ _ _ hc hb))

theorem plucker (f g : PR 2) (a b c d r s u v : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN g b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN g d)
    (hr : Γ ⊢[PRAAx] pointCN f r) (hs : Γ ⊢[PRAAx] pointCN g s)
    (hu : Γ ⊢[PRAAx] pointCN f u) (hv : Γ ⊢[PRAAx] pointCN g v) :
    let F := minorF f g
    Γ ⊢[PRAAx] crossEquivalent (multiplyF F F) (minorF F F)
      (multiplyData F F (minor f g a b c d) (minor f g r s u v))
      (minor F F (minor f g a b u v) (minor f g r s a b)
        (minor f g c d u v) (minor f g r s c d)) := by
  intro F
  ipra_name_ring with [ha,hb,hc,hd,hr,hs,hu,hv] using [F,minorF,minor]

#print axioms regular
#print axioms plucker

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityMinor
