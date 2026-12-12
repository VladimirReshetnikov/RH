import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkFilling

/-! Separate the arithmetic of the selected primes from the two
mass inputs. The Bessel factor uses the actual product of the
target parameter differences at the two place weights. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions

open_ipra
open SpreadLinkFilling (range sizes bessel)
open SpreadLinkRoot (weights)
open SpreadLinkRatio (lifts level combined estimates volume dimensions)
open SpreadBesselColumns (extra)
open SpreadBesselFactorials (series positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tests (b q r N k f ρ w u H P Q : PTm n) :=
  range b q r N k f ρ ⋏
  level b (q*r) N f ρ (combined (weights b w u f) P ρ f) (combined one Q ρ f) ⋏
  le one Q ⋏ le P (b*Q) ⋏ le (weights b w u f) (pw b f*one) ⋏
  le one k ⋏ le one w ⋏ le w b ⋏ le u f ⋏ le (two*lifts ρ*extra k (lifts ρ) H) w

def masses (b k f ρ w u H P Q X Y J : PTm n) :=
  le one J ⋏ volume P Q k f ρ X J (series k (pred (lifts ρ))) ⋏
    SpreadBesselDegree.envelope k (lifts ρ) b w H u f Y J

ipra_subst tests
ipra_subst masses

theorem paid (b q r N k f ρ w u H P Q X Y J : PTm n)
    (h : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (mass : Γ ⊢[PRAAx] masses b k f ρ w u H P Q X Y J) :
    Γ ⊢[PRAAx] estimates b k f ρ X Y (weights b w u f) one P Q J
      (series k (pred (lifts ρ))) := by
  unfold tests at h
  unfold masses at mass
  ipra_rcases h as ⟨_,_,hq,cap,wt,hk,hw,wb,uf,small⟩
  ipra_rcases mass as ⟨hj,v,d⟩
  exact .andI (le_refl one) (.andI hq (.andI hj (.andI (positive _ _)
    (.andI wt (.andI cap (.andI v
      (SpreadBesselDegree.estimate k ρ b w H u f Y J hk hw wb uf small d)))))))

theorem scale (G d L b q r N k f ρ w u H P Q X Y J B C W : PTm n)
    (h : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (card : Γ ⊢[PRAAx] sizes G d L k N f B C X Y W)
    (mass : Γ ⊢[PRAAx] masses b k f ρ w u H P Q X Y J) :
    Γ ⊢[PRAAx] dimensions G d L (bessel q r k f ρ B) b (q*r) N k f ρ B C X Y W :=
  SpreadLinkFilling.scale G d L b q r N k f ρ B C X Y W (weights b w u f) one P Q J
    (series k (pred (lifts ρ))) h.andE₁ card (paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h mass) h.andE₂.andE₁

#print axioms scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions
