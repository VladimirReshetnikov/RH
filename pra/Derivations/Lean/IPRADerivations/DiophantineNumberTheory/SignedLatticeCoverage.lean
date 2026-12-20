import IPRADerivations.DiophantineNumberTheory.SignedLatticeBounds
import IPRADerivations.DiophantineNumberTheory.SignedQuotientOffsets

/-! # Inner and outer squares for centered lattice indices -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedLatticeCoverage

open_ipra
open SignedEuclidean (quotient subst_quotient)
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open SignedQuotientOffsets (mode mode_bound index_bound)
open SignedLatticeParity (first second)
open SignedLatticeBounds (add_both inside outside)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst first [subst_quotient,ZT.subst_add,ZT.subst_ofNat]
ipra_subst second [subst_first,ZT.subst_sub]

def margin (N : PTm n) (b s : ZT n) := zabs (quotient b N) + zabs (quotient s N)
def radius (N T : PTm n) (b s : ZT n) := margin N b s + succ T
def width (N L : PTm n) (b s : ZT n) := succ (margin N b s + (L+L+one))

@[simp] theorem subst_margin {m : ℕ} (σ : Fin n → PTm m) (N : PTm n) (b s : ZT n) :
    Syn.subst σ (margin N b s) = margin (Syn.subst σ N) (b.subst σ) (s.subst σ) := by
  unfold margin
  rw [PTm.subst_add]
  simp only [subst_zabs, subst_quotient]


ipra_subst radius
ipra_subst width

def inBox (L : PTm n) (i j : ZT n) : Fm PTm n :=
  le (zabs (first i j)) L ⋏ le (zabs (second i j)) L

@[simp] theorem subst_inBox {m : ℕ} (σ : Fin n → PTm m) (L : PTm n) (i j : ZT n) :
    (inBox L i j).subst σ = inBox (Syn.subst σ L) (i.subst σ) (j.subst σ) := by
  simp only [inBox, Fm.subst_and, subst_le, subst_zabs, subst_first, subst_second]

theorem core (left right : Bool) (N T L j k : PTm n) (b s : ZT n)
    (fit : Γ ⊢[PRAAx] le (radius N T b s) L)
    (hj : Γ ⊢[PRAAx] le j T) (hk : Γ ⊢[PRAAx] le k T) :
    Γ ⊢[PRAAx] inBox L (mode left N b j) (mode right N s k) := by
  apply inside
  · exact le_trans (mode_bound left N j b)
      (le_trans (add_both (le_add_right _ _) ((succ_monus_succ _ _).eqTrans hj)) fit)
  · exact le_trans (mode_bound right N k s)
      (le_trans (add_both (le_add_left _ _) ((succ_monus_succ _ _).eqTrans hk)) fit)

theorem support (left right : Bool) (N L j k : PTm n) (b s : ZT n)
    (h : Γ ⊢[PRAAx] inBox L (mode left N b j) (mode right N s k)) :
    Γ ⊢[PRAAx] lt j (width N L b s) ⋏ lt k (width N L b s) := by
  have p := outside _ _ _ h.andE₁ h.andE₂
  exact .andI ((succ_monus_succ _ _).eqTrans
    (le_trans (index_bound left N j b) (add_both (le_add_right _ _) p.andE₁)))
    ((succ_monus_succ _ _).eqTrans
      (le_trans (index_bound right N k s) (add_both (le_add_left _ _) p.andE₂)))

#print axioms core
#print axioms support

end LeanProofs.IPRA.DiophantineNumberTheory.SignedLatticeCoverage

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRadius
export LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientOffsets (mode_bound index_bound)
export LeanProofs.IPRA.DiophantineNumberTheory.SignedLatticeCoverage
  (subst_first subst_second margin radius width subst_margin subst_radius subst_width inBox subst_inBox core support)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRadius
