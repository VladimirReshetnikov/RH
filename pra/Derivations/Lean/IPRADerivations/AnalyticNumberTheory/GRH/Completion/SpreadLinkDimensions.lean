import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkRatio
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes

/-! Clear the mass and degree denominators in the source and
target dimensions. The data use a common denominator W, a lower
numerator X for mass in rank k and an upper numerator Y for
degree times mass in the target rank. H is the order of the reduced
Levi group and C counts the Bessel coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SpreadLinkLabels (space)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unipotent (M f ρ k : PTm n) := pw M (f*(ρ*(two*k+two*ρ+one)))

def source (N k f C X : PTm n) := pw (pred (pw N k)) f*C*X

def scale (k f C : PTm n) := C*pw (fact (pred k)) f

def dimensions (G d L B b M N k f ρ H C X Y W : PTm n) :=
  let U := unipotent M f ρ k
  let V := source N k f C X
  le one W ⋏ le one C ⋏ le B (H*U) ⋏ le (H*V) (d*W) ⋏ le (L*W) (G*Y) ⋏
    comparison b M (k*f) V (U*Y) (scale k f C)

ipra_subst unipotent
ipra_subst source
ipra_subst scale [fact]
ipra_subst dimensions

theorem cancel (G d L B P H U V Y W : PTm n)
    (hw : Γ ⊢[PRAAx] le one W)
    (bessel : Γ ⊢[PRAAx] le B (H*U))
    (src : Γ ⊢[PRAAx] le (H*V) (d*W))
    (tgt : Γ ⊢[PRAAx] le (L*W) (G*Y))
    (ratio : Γ ⊢[PRAAx] le (P*(U*Y)) V) :
    Γ ⊢[PRAAx] le (P*(B*L)) (G*d) := by
  apply Common.mul_cancel_le hw
  ipra_le 𝔞 P*𝔞 B*sl tgt + 𝔞 P*𝔞 G*𝔞 Y*sl bessel + 𝔞 H*𝔞 G*sl ratio + 𝔞 G*sl src

theorem room (G d L B b M N k f ρ H C X Y W : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le (pw b (num 19)) M)
    (e : Γ ⊢[PRAAx] dimensions G d L B b M N k f ρ H C X Y W) :
    Γ ⊢[PRAAx] space b k f G d L B := by
  dsimp only [dimensions] at e
  ipra_rcases e as ⟨hw,hc,bessel,src,tgt,ratio⟩
  have hs : Γ ⊢[PRAAx] le one (scale k f C) :=
    Common.one_le_mul _ _ hc (pw_one_le (Common.one_le_of_pos (Primes.fact_pos _)) _)
  exact cancel _ _ _ _ _ _ _ _ _ _ hw bessel src tgt (lower _ _ _ _ _ _ hb hm hs ratio)

#print axioms room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio
