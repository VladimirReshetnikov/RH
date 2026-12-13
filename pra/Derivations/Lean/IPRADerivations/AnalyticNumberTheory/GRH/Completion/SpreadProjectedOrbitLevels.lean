import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLevelEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalContextProjection

/-! The two level primes may pay separately for the energy discarded at each translate. The finite index set is internal, so termwise checks in a maximal family suffice. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalArgmin (left)
open RationalGaussianEmbedding (scalarZero)
open RationalSupMetric (numeratorOf)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive_congr positive_add)
open GaussianRationalRightMapRank (rightMap)
open SpreadMatrixTrace (same)
open SpreadMatrixCompression (energy)
open SpreadGramError (lost removed joint_loss)
open SpreadOrthogonalProjector (gram)
open SpreadProjectionPairing (orthogonal)
open SpreadInducedAction (coisometry)
open SpreadLevelScale (share combined combined_of_shares)
open SpreadTranslatedTable (translate subst_translate)
open TerminalContext (Consistent Uses close all_of_instances)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Ω : Set (Fm PTm n)}

theorem of_shares (P Q R Y v M d : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q M)
    (hr : Γ ⊢[PRAAx] coisometry R v M)
    (both : Γ ⊢[PRAAx] same (gram R v M) (rightMap P Q M M M) M M)
    (a : Γ ⊢[PRAAx] share (removed P Y M d) M d)
    (b : Γ ⊢[PRAAx] share (removed Q Y M d) M d) :
    Γ ⊢[PRAAx] missing R Y v M d SpreadLevelScale.discarded := by
  have total := combined_of_shares P Q Y M d a b
  exact positive_congr (by ipra_gauss_eq)
    (positive_add _ _ total (joint_loss P Q R Y v M d hp hq hr both))

private def test (R Y v M d w : PTm n) : BFm n :=
  let q := qsub (naturalPoint (d*w)) (energy (lost R Y v M d) M d)
  .and (.eq (left (sndT q) scalarZero) (left scalarZero (sndT q)))
    (.le (numeratorOf (fstT q)).neg (numeratorOf (fstT q)).pos)

theorem discarded_of_instances (S : PTm 3) (R G v M d y w : PTm n)
    (max : Maximal Consistent Ω)
    (a : ∀ g : PTm n, lt g G ∈ Ω → missing R (translate S M d g y) v M d w ∈ Ω) :
    discarded S R G v M d y w ∈ Ω := by
  let Y := translate S (Syn.shift M) (Syn.shift d) (var 0) (Syn.shift y)
  refine all_of_instances (test (Syn.shift R) Y (Syn.shift v) (Syn.shift M)
    (Syn.shift d) (Syn.shift w)) G max ?_
  intro g hg
  change (missing (Syn.shift R) Y (Syn.shift v) (Syn.shift M) (Syn.shift d)
    (Syn.shift w)).subst (Syn.inst g) ∈ Ω
  simpa only [Y,subst_missing,subst_translate,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using a g hg

theorem discarded_of_shares (S : PTm 3) (P Q R G v M d y : PTm n)
    (max : Maximal Consistent Ω)
    (hp : orthogonal P M ∈ Ω) (hq : orthogonal Q M ∈ Ω) (hr : coisometry R v M ∈ Ω)
    (both : same (gram R v M) (rightMap P Q M M M) M M ∈ Ω)
    (a : ∀ g : PTm n, lt g G ∈ Ω → share (removed P (translate S M d g y) M d) M d ∈ Ω)
    (b : ∀ g : PTm n, lt g G ∈ Ω → share (removed Q (translate S M d g y) M d) M d ∈ Ω) :
    discarded S R G v M d y SpreadLevelScale.discarded ∈ Ω := by
  apply discarded_of_instances _ _ _ _ _ _ _ _ max
  intro g hg
  let Y := translate S M d g y
  let Δ := [orthogonal P M,orthogonal Q M,coisometry R v M,
    same (gram R v M) (rightMap P Q M M M) M M,share (removed P Y M d) M d,share (removed Q Y M d) M d]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Y,Uses,hp,hq,hr,both,a g hg,b g hg])
    (of_shares _ _ _ _ _ _ _ (get 0) (get 1) (get 2) (get 3) (get 4) (get 5))

#print axioms of_shares
#print axioms discarded_of_instances
#print axioms discarded_of_shares

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
