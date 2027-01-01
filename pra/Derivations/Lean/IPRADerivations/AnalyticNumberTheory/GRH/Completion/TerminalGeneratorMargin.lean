import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorClass
import IPRADerivations.Analysis.Gamma.Names.Symmetry.GaussianGammaRealValues

/-! Scalar allowances for a sampled Gram side. Only the selected
squared covolume and the auxiliary squared lengths need headroom.
Any strict rational gaps permit an explicit common precision. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaRealValues (scalar_radius_of_embedded_distance)
open GaussianRationalMetric (distanceBounded)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (embed)
open RationalSupMetric (denominatorOf)
open RationalValueBounds (crossLeft upper_of_radius upper_order_right denominator_positive)
open TerminalGeneratorFilling (rect)
open TerminalGeneratorGram (selectedCost diagonalCost selected diagonal)
open TerminalGramCompletion (side)
open TerminalRowGramMixedHadamard (auxiliaryColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

def cost (a b E : PTm n) := E*denominatorOf a*denominatorOf b
def reserve (a b E R : PTm n) := le (R*crossLeft a b + cost a b E) (R*crossLeft b a)
def strict (a b : PTm n) := lt (crossLeft a b) (crossLeft b a)

def demand (b r E B L₀ M₀ L M : PTm n) :=
  one+cost L₀ L (selectedCost b r E B)+cost M₀ M (diagonalCost b E B)

def ready (b r E B L₀ M₀ L M R : PTm n) :=
  le one R ⋏ reserve L₀ L (selectedCost b r E B) R ⋏ reserve M₀ M (diagonalCost b E B) R

ipra_subst cost
ipra_subst reserve
ipra_subst strict
ipra_subst demand
ipra_subst ready

theorem paid (a b E R : PTm n) (h : Γ ⊢[PRAAx] strict a b)
    (p : Γ ⊢[PRAAx] le (cost a b E) R) : Γ ⊢[PRAAx] reserve a b E R := by
  unfold strict at h
  unfold reserve
  ipra_le 𝔞 R*sl h + sl p

theorem sufficient (b r E B L₀ M₀ L M R : PTm n)
    (hL : Γ ⊢[PRAAx] strict L₀ L) (hM : Γ ⊢[PRAAx] strict M₀ M)
    (p : Γ ⊢[PRAAx] le (demand b r E B L₀ M₀ L M) R) :
    Γ ⊢[PRAAx] ready b r E B L₀ M₀ L M R := by
  exact .andI (le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) p)
    (.andI (paid _ _ _ _ hL (le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) p))
      (paid _ _ _ _ hM (le_trans (le_add_left _ _) p)))

theorem absorb {x y a b E R : PTm n} (hR : Γ ⊢[PRAAx] le one R)
    (e : Γ ⊢[PRAAx] distanceBounded (embed x) (embed y) E R)
    (bound : Γ ⊢[PRAAx] rationalLE y a) (p : Γ ⊢[PRAAx] reserve a b E R) :
    Γ ⊢[PRAAx] rationalLE x b := by
  have u := upper_order_right x y a E R (upper_of_radius _ _ _ _
    (scalar_radius_of_embedded_distance _ _ _ _ hR e)) bound
  change Γ ⊢[PRAAx] le (crossLeft x b) (crossLeft b x)
  apply Common.mul_cancel_le hR
  apply Common.mul_cancel_le (denominator_positive a)
  unfold reserve cost at p
  ipra_le 𝔞 (denominatorOf b)*sl u + 𝔞 (denominatorOf x)*sl p using
    unfold crossLeft
    ipra_simps
    ring

theorem transfer (X Y b k r E B L₀ M₀ L M R : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r k)
    (h : Γ ⊢[PRAAx] rect X Y b k E B R)
    (p : Γ ⊢[PRAAx] ready b r E B L₀ M₀ L M R)
    (src : Γ ⊢[PRAAx] side w Y b k r zero L₀ M₀) :
    Γ ⊢[PRAAx] side w X b k r zero L M := by
  have hR := p.andE₁
  have c := p.andE₂.andE₂
  have aux := src.andE₂
  refine .andI (absorb hR (selected _ _ _ _ _ _ _ _ hb hR h hr) src.andE₁ p.andE₂.andE₁) ?_
  unfold auxiliaryColumns
  ipra_enter [hj,hs] with [h,hR,c,aux]
  ipra_scope j sh Δ
  ipra_specialize aux at j as a with [hj,hs] using [auxiliaryColumns]
  exact absorb hR (diagonal _ _ _ _ _ _ _ _ hR h hj) a c

#print axioms sufficient
#print axioms absorb
#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorMargin
