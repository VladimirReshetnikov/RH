import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadDualProduct

/-! Size calculation for the split character estimate. Record a
first vector, a last covector, the strict upper blocks and a k by k
matrix at each place. The covector can be varied by all 2r+1
Krylov probes. The resulting injection costs exactly the volume
of the full matrix space divided by the size of the support. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDualVolume

open_ipra
open SpreadClassMass (pred_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dimension (r k : PTm n) := two*r+one+k
def upper (r k : PTm n) := two*r*(r+k)+r
def support (p r k s : PTm n) := pw (pw p (upper r k)) s
def matrices (p r k s : PTm n) := pw (pw p (dimension r k*dimension r k)) s
def probes (p r s : PTm n) := pw (pw p (two*r+one)) s
def labels (p r k s : PTm n) :=
  let v := pw p (dimension r k)
  pw (v*v*pw p (upper r k)*pw p (k*k)) s

ipra_subst dimension
ipra_subst upper
ipra_subst support
ipra_subst matrices
ipra_subst probes
ipra_subst labels

theorem volume (p r k s : PTm n) :
    Γ ⊢[PRAAx] labels p r k s * support p r k s ≐ probes p r s * matrices p r k s := by
  dsimp only [labels,support,probes,matrices,dimension,upper]
  refine (pw_mul_bases _ _ _).eqSymm.eqTrans (Prf.eqTrans (congrAp2 powF (.eqRefl _) ?_) (pw_mul_bases _ _ _))
  ipra_pow_eq

theorem paired (p r k s B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (pairs : Γ ⊢[PRAAx] le (probes p r s*B) (labels p r k s)) :
    Γ ⊢[PRAAx] le (support p r k s*B) (matrices p r k s) := by
  have h := mul_le_mul_right (support p r k s) pairs
  exact Common.mul_cancel_le (pw_one_le (pw_one_le hp (two*r+one)) s)
    (le_congr (by unfold probes; ipra_ring) (volume _ _ _ _) h)

theorem density (p s M G bad : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le (two*s) (pred p))
    (cover : Γ ⊢[PRAAx] le M (G+bad))
    (singular : Γ ⊢[PRAAx] le (pred p*bad) (s*M)) :
    Γ ⊢[PRAAx] le M (G*two) := by
  refine Common.mul_cancel_le (pred_pos hp) ?_
  have h := mul_le_mul_left (pred p) cover
  have k := mul_le_mul_right M hs
  ipra_le! with [h,k,singular]

theorem bound (p r k s B G bad : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le (two*s) (pred p))
    (cover : Γ ⊢[PRAAx] le (matrices p r k s) (G+bad))
    (singular : Γ ⊢[PRAAx] le (pred p*bad) (s*matrices p r k s))
    (pairs : Γ ⊢[PRAAx] le (probes p r s*B) (labels p r k s)) :
    Γ ⊢[PRAAx] le (support p r k s*B) (G*two) :=
  le_trans (paired _ _ _ _ _ (le_trans Common.one_le_two hp) pairs)
    (density _ _ _ _ _ hp hs cover singular)

#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadDualVolume
