import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedResidue
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelUnit
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueMean

/-! # The mean bound over the second test vector with rational Gram weights -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel

open_ipra
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex (translations subst_translations)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueOrbit
  (hits hits_of_credits mass subst_hits subst_mass)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueAxes
  (limit subst_limit query subst_query axes)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueMean (array bounded mean)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (regular total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def away (p w D X Y : PTm 2) (G N q u y z H i j : PTm n) :=
  neg (zero ≐ i) ⟶ neg (zero ≐ j) ⟶
    conditions p D X Y G N q u (query i j z) ⋏
      le (mass w X G y (query i j z)) H ⋏ le (mass w Y G y (query i j z)) H

def line (p w D X Y K : PTm 2) (G M N q u y z H i : PTm n) :=
  regular (array D X Y) K G M q (pairT i z) ⋏
    Fm.all (lt (var 0) (Syn.shift M) ⟶ away p w D X Y (Syn.shift G)
      (Syn.shift N) (Syn.shift q) (Syn.shift u) (Syn.shift y) (Syn.shift z)
      (Syn.shift H) (Syn.shift i) (var 0))

ipra_subst away
ipra_subst line [Syn.subst_shift,Syn.shift_subst]

variable {F w p inv D X Y K : PTm 2} {S m d G M N q R x u y z H i j : PTm n}
  (gs : Γ ⊢[PRAAx] symmetric S m) (gp : Γ ⊢[PRAAx] positivePivots S m)
  (hG : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] le one R)
  (hN : Γ ⊢[PRAAx] le N (R*R))
  (perm : Γ ⊢[PRAAx] translations p inv G u)

include gs gp hG hR hN perm

section

variable {Z : PTm 3} {V : ZB3} {J v t : PTm n}
  (kernel : Γ ⊢[PRAAx] gram Z F S m d G x t)
  (hJ : Γ ⊢[PRAAx] le one J)
  (fac : Γ ⊢[PRAAx] factor (relative p w) Z V G J (pairT u y) t v)

include kernel hJ fac

theorem factored_pointwise (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] away p w D X Y G N q u y z H i j) :
    Γ ⊢[PRAAx] le (q*hits w D X Y G y (query i j z))
      (limit q (ap2 (sumF w) G y) (R*H) i j) := by
  refine axes _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi,hj] with [a,gs,gp,hG,hR,hN,hq,perm,kernel,hJ,fac]
  have r := (a.impE hi).impE hj
  have e := factored_positive R gs gp hG hq hJ perm kernel fac r.andE₁
  refine le_congr (.eqRefl _) (congrAdd (.eqRefl _) (mul_assoc _ _ _)) ?_
  exact hits_of_credits _ _ _ _ _ _ _ _ _ _ _ hq hR hN r.andE₂.andE₁ r.andE₂.andE₂ e

theorem factored_line_bound (hq : Γ ⊢[PRAAx] le two q) (hM : Γ ⊢[PRAAx] le one M)
    (a : Γ ⊢[PRAAx] line p w D X Y K G M N q u y z H i) :
    let T := ap2 (sumF w) G y
    Γ ⊢[PRAAx] le (M*total w K G y (pairT i z)) (M*(eqb zero i*T)+T+M*(R*H)) := by
  have hp := le_congr (.eqRefl _) (Common.pos_of_two_le hq) hq
  have hq' := le_trans Common.one_le_two hq
  refine mean _ _ _ _ _ _ _ _ _ _ _ _ (by ipra_le sl hp) hM a.andE₁ ?_
  unfold bounded
  ipra_enter [hj] with [gs,gp,hG,hR,hN,hq',perm,kernel,hJ,fac] using
    [subst_symmetric,subst_positivePivots,subst_hits,subst_limit,subst_query,subst_translations,subst_gram,subst_factor]
  exact factored_pointwise gs gp hG hR hN perm kernel hJ fac hq' (a.andE₂.allOpen.wk.impE hj)

end

variable (kernel : Γ ⊢[PRAAx] gram (relative p w) F S m d G x (pairT u y))
include kernel

theorem pointwise (hq : Γ ⊢[PRAAx] le one q)
    (a : Γ ⊢[PRAAx] away p w D X Y G N q u y z H i j) :
    Γ ⊢[PRAAx] le (q*hits w D X Y G y (query i j z))
      (limit q (ap2 (sumF w) G y) (R*H) i j) :=
  factored_pointwise gs gp hG hR hN perm kernel (le_refl one) (unit_factor _ _ _) hq a

theorem line_bound (hq : Γ ⊢[PRAAx] le two q) (hM : Γ ⊢[PRAAx] le one M)
    (a : Γ ⊢[PRAAx] line p w D X Y K G M N q u y z H i) :
    let T := ap2 (sumF w) G y
    Γ ⊢[PRAAx] le (M*total w K G y (pairT i z)) (M*(eqb zero i*T)+T+M*(R*H)) :=
  factored_line_bound gs gp hG hR hN perm kernel (le_refl one) (unit_factor _ _ _) hq hM a

#print axioms factored_line_bound
#print axioms line_bound

end LeanProofs.IPRA.Analysis.RationalNaturalKernel
