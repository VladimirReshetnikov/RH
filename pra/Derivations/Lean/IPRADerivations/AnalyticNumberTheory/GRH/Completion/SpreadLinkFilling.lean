import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkTerminal

/-! Joint numeric conditions for the full and proper fixer cases.
The residue primes are q and r. The auxiliary prime is N. Both the
geometric rank and the number of leading minors are computed from
the rank k and the frame parameter ρ. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling

open_ipra
open SpreadLinkReduction (Tables)
open SpreadLinkLabels (labels)
open SpreadLinkRatio (lifts unipotent source combined wide estimates level dimensions)
open SpreadMinorBudget (admissible)
open SpreadLinkTerminal (inputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def interval (b q : PTm n) := le (pw b (num 10)) q ⋏ le q (pw b (num 11))

def range (b q r N k f ρ : PTm n) :=
  le (pw two (num 32)) b ⋏ le (succ ρ) b ⋏ wide k (lifts ρ) ⋏
    le one f ⋏ le two N ⋏ interval b q ⋏ interval b r

def bessel (q r k f ρ H : PTm n) := H*unipotent (q*r) f ρ k

def sizes (G d L k N f H C X Y W : PTm n) :=
  le one W ⋏ le one C ⋏ le (H*source N k f C X) (d*W) ⋏ le (L*W) (G*Y)

ipra_subst interval
ipra_subst range
ipra_subst bessel
ipra_subst sizes

theorem guards (b q r N k f ρ : PTm n) (h : Γ ⊢[PRAAx] range b q r N k f ρ) :
    Γ ⊢[PRAAx] le (num 9) b ⋏ le (num 5) k ⋏ le (pw b (num 19)) (q*r) ⋏
      le (q*r) (pw b (num 23)) ⋏ admissible b q k (succ ρ) (k+(two*ρ+one)) := by
  unfold range at h
  ipra_rcases h as ⟨size,n,wide',_hf,_hn,hq,hr⟩
  have hb : Γ ⊢[PRAAx] le (num 9) b := le_trans (by ipra_pow_le) size
  have pos : Γ ⊢[PRAAx] le one b := by ipra_le! with [hb]
  unfold wide lifts at wide'
  refine .andI hb (.andI (by ipra_le! with [wide']) (.andI ?_ (.andI ?_ ?_)))
  · exact le_trans (by ipra_pow_le with [pos]) (Common.mul_le_mul hq.andE₁ hr.andE₁)
  · exact le_trans (Common.mul_le_mul hq.andE₂ hr.andE₂) (by ipra_pow_le with [pos])
  · exact .andI (by ipra_le! with [hb]) (.andI n (.andI (by ipra_le! with [wide']) (.andI (by ipra_le!) hq)))

theorem scale (G d L b q r N k f ρ H C X Y W A B P Q J F : PTm n)
    (h : Γ ⊢[PRAAx] range b q r N k f ρ)
    (card : Γ ⊢[PRAAx] sizes G d L k N f H C X Y W)
    (mass : Γ ⊢[PRAAx] estimates b k f ρ X Y A B P Q J F)
    (low : Γ ⊢[PRAAx] level b (q*r) N f ρ (combined A P ρ f) (combined B Q ρ f)) :
    Γ ⊢[PRAAx] dimensions G d L (bessel q r k f ρ H) b (q*r) N k f ρ H C X Y W := by
  have e := guards _ _ _ _ _ _ _ h
  have hb : Γ ⊢[PRAAx] le two b := by ipra_le! with [e.andE₁]
  have hk : Γ ⊢[PRAAx] le one k := by ipra_le! with [e.andE₂.andE₁]
  have wide' := h.andE₂.andE₂.andE₁
  have t := h.andE₂.andE₂.andE₂
  have bound := SpreadLinkRatio.allowance_of_estimates _ _ _ _ _ _ _ _ _ _ _ _ h.andE₁ wide' t.andE₁ mass
  unfold sizes at card
  ipra_rcases card as ⟨hw,hc,src,tgt⟩
  exact .andI hw (.andI hc (.andI (le_refl _) (.andI src (.andI tgt
    (SpreadLinkRatio.growth _ _ _ _ _ _ _ _ _ _ _ _ bound.andE₁ hk e.andE₂.andE₂.andE₂.andE₁
      t.andE₂.andE₁ low bound.andE₂ (SpreadLinkRatio.paid _ _ _ _ hb wide'))))))

theorem terminal (t : Tables) (save load : PTm 2)
    (G d L b q r N k f ρ H C X Y W A B P Q J F z i u x : PTm n)
    (h : Γ ⊢[PRAAx] range b q r N k f ρ)
    (card : Γ ⊢[PRAAx] sizes G d L k N f H C X Y W)
    (mass : Γ ⊢[PRAAx] estimates b k f ρ X Y A B P Q J F)
    (low : Γ ⊢[PRAAx] level b (q*r) N f ρ (combined A P ρ f) (combined B Q ρ f))
    (rank : Γ ⊢[PRAAx] le (inst2 t.rank i z) f)
    (lab : Γ ⊢[PRAAx] labels save load t.fixer t.scalar
      (pw (q*r) f*bessel q r k f ρ H) G (pairT i z) u x) :
    Γ ⊢[PRAAx] inputs t save load G d L (bessel q r k f ρ H) b (q*r) N k f ρ H C X Y W z i u x := by
  have e := (guards _ _ _ _ _ _ _ h).andE₂
  have v := scale _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h card mass low
  exact .andI e.andE₁ (.andI h.andE₂.andE₂.andE₂.andE₁ (.andI rank (.andI e.andE₂.andE₁
    (.andI e.andE₂.andE₂.andE₁ (.andI v lab)))))

#print axioms terminal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling
