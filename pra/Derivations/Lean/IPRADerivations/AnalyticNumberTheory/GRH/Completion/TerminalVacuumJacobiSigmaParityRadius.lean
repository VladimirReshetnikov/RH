import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityBounds

/-! Explicit nested cutoff squares for the centered Jacobi indices, including both choices of direction and arbitrary signed addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRadius

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient subst_remainder)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat zabs_tri zabs_neg zabs_scale zabs_congr subst_zabs)
open TerminalVacuumJacobiIndex (mode stepIndex subst_mode)
open TerminalVacuumJacobiSigmaParityInverse (first second)
open TerminalVacuumJacobiSigmaParityBounds (plus add_both inside outside)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst first [subst_quotient,ZT.subst_add,ZT.subst_ofNat]
ipra_subst second [subst_first,ZT.subst_sub]

def margin (N : PTm n) (b s : ZT n) := zabs (quotient b N) + zabs (quotient s N)
def radius (N T : PTm n) (b s : ZT n) := margin N b s + succ T
def width (N L : PTm n) (b s : ZT n) := succ (margin N b s + (L+L+one))
ipra_subst margin [subst_zabs,subst_quotient]
ipra_subst radius
ipra_subst width

def inBox (L : PTm n) (i j : ZT n) : Fm PTm n :=
  le (zabs (first i j)) L ⋏ le (zabs (second i j)) L
ipra_subst inBox [subst_zabs,subst_first,subst_second]

theorem mode_bound (back : Bool) (N j : PTm n) (b : ZT n) :
    Γ ⊢[PRAAx] le (zabs (mode back N b j)) (zabs (quotient b N)+succ j) := by
  have st : Γ ⊢[PRAAx] le (zabs (stepIndex back j)) (succ j) := by
    cases back
    · exact le_congr (zabs_ofNat j).eqSymm (.eqRefl _) (le_succ_self j)
    · exact le_congr ((zabs_neg _).eqTrans (zabs_ofNat (succ j))).eqSymm (.eqRefl _) (le_refl _)
  exact le_trans (plus _ _) (add_both (le_congr (zabs_neg _).eqSymm (.eqRefl _) (le_refl _)) st)

theorem index_bound (back : Bool) (N j : PTm n) (b : ZT n) :
    Γ ⊢[PRAAx] le j (zabs (quotient b N)+zabs (mode back N b j)) := by
  have st : Γ ⊢[PRAAx] le j (zabs (stepIndex back j)) := by
    cases back
    · exact le_congr (.eqRefl _) (zabs_ofNat j).eqSymm (le_refl j)
    · exact le_congr (.eqRefl _) ((zabs_neg _).eqTrans (zabs_ofNat (succ j))).eqSymm (le_succ_self j)
  have e : Γ ⊢[PRAAx] ZT.eq (quotient b N+mode back N b j) (stepIndex back j) := by ipra_lc [mode]
  exact le_trans st (le_congr (zabs_congr (ZT.toZ_eq e)) (.eqRefl _) (plus _ _))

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

#print axioms mode_bound
#print axioms index_bound
#print axioms core
#print axioms support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRadius
