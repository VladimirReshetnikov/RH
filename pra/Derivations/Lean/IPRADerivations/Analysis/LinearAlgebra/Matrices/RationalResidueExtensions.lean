import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalResidueMean
import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerExtension

/-! # Pay both stabilizers by refining a maximizing assignment

Each nonzero pair supplies two possibly different children. Their
ranks strictly increase, so both masses fit the same allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex (translations)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (restrict regular total)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueAxes (query subst_query)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueMean (array)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerGram (cosets)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerExtension
  (child peak cap pay subst_peak subst_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def refinements (p f rank a e D X Y : PTm 2) (I G N q u z i t j l : PTm n) :=
  let r := query j l t
  neg (zero ≐ j) ⟶ neg (zero ≐ l) ⟶
    conditions p D X Y G N q u r ⋏ child f rank a X I G z i r ⋏ child f rank e Y I G z i r

def sample (p f rank a e D X Y K : PTm 2) (I G M N q u z i t j : PTm n) :=
  regular (array D X Y) K G M q (pairT j t) ⋏
    Fm.all (lt (var 0) (Syn.shift M) ⟶ refinements p f rank a e D X Y (Syn.shift I)
      (Syn.shift G) (Syn.shift N) (Syn.shift q) (Syn.shift u)
      (Syn.shift z) (Syn.shift i) (Syn.shift t) (Syn.shift j) (var 0))

ipra_subst refinements
ipra_subst sample [Syn.subst_shift,Syn.shift_subst]

variable {w p f rank a e D X Y K : PTm 2} {I G M N q u z i t j b k y : PTm n}

theorem sample_line
    (hb : Γ ⊢[PRAAx] le one b)
    (sel : Γ ⊢[PRAAx] i ≐ peak w f rank I G b k y z)
    (h : Γ ⊢[PRAAx] sample p f rank a e D X Y K I G M N q u z i t j) :
    Γ ⊢[PRAAx] line p (restrict w f) D X Y K G M N q u (pairT y (pairT i z)) t
      (cap w f G b k y z i) j := by
  refine .andI h.andE₁ ?_
  ipra_enter [hl] with [hb,sel] using [subst_away,subst_peak,subst_cap]
  have pair := h.andE₂.allOpen.wk.impE hl
  ipra_enter [hj,hv] with [hb,sel,pair]
  have r := (pair.impE hj).impE hv
  exact .andI r.andE₁ (.andI (pay _ _ _ _ _ _ _ _ _ _ _ _ _ hb sel r.andE₂.andE₁)
    (pay _ _ _ _ _ _ _ _ _ _ _ _ _ hb sel r.andE₂.andE₂))

theorem sample_bound {F c inv : PTm 2} {S m d x J R : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric S m) (gp : Γ ⊢[PRAAx] positivePivots S m)
    (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] le one R) (hN : Γ ⊢[PRAAx] le N (R*R))
    (perm : Γ ⊢[PRAAx] translations p inv G u)
    (kernel : Γ ⊢[PRAAx] gram (relative p w) F S m d G x (pairT u y))
    (hJ : Γ ⊢[PRAAx] le one J) (labels : Γ ⊢[PRAAx] cosets p f c G J u (pairT i z))
    (hq : Γ ⊢[PRAAx] le two q) (hM : Γ ⊢[PRAAx] le one M)
    (hb : Γ ⊢[PRAAx] le one b)
    (sel : Γ ⊢[PRAAx] i ≐ peak w f rank I G b k y z)
    (h : Γ ⊢[PRAAx] sample p f rank a e D X Y K I G M N q u z i t j) :
    let r := pairT y (pairT i z)
    let T := ap2 (sumF (restrict w f)) G r
    Γ ⊢[PRAAx] le (M*total (restrict w f) K G r (pairT j t))
      (M*(eqb zero j*T)+T+M*(R*cap w f G b k y z i)) :=
  factored_line_bound gs gp hG hR hN perm kernel hJ (coset_factor w y labels) hq hM
    (sample_line hb sel h)

#print axioms sample_bound

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
