import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionFactor

/-! Match the product of two projected ranges with a given orthogonal projection. It suffices to check that the target lies in both spans and reproduces the mixed inner products on the generators. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same chain flip pre post star assoc reverse_product subst_same)
open SpreadOrthogonalProjector (adjoint subst_adjoint gram)
open SpreadProjectionPairing (orthogonal)
open SpreadSplit.RegularFrame (contains combinations replace_columns)
open SpreadProjectorSize (onto)
open SpreadInducedAction (coisometry projection)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mixed (A B D M : PTm n) :=
  same (rightMap (adjoint A M M) B M M M)
    (rightMap (adjoint A M M) (rightMap D B M M M) M M M) M M
ipra_subst mixed

theorem reverse_fixed (P D M : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hd : Γ ⊢[PRAAx] orthogonal D M)
    (e : Γ ⊢[PRAAx] contains P D M M) :
    Γ ⊢[PRAAx] same D (rightMap D P M M M) M M :=
  chain (flip hd.andE₁) (chain (star (flip e)) (chain (reverse_product P D M M M)
    (chain (post _ _ hd.andE₁) (pre D M hp.andE₁))))

theorem intersection (A B D M : PTm n)
    (a : Γ ⊢[PRAAx] orthogonal (onto A M M) M) (b : Γ ⊢[PRAAx] orthogonal (onto B M M) M)
    (d : Γ ⊢[PRAAx] orthogonal D M)
    (u : Γ ⊢[PRAAx] contains (onto A M M) D M M) (v : Γ ⊢[PRAAx] contains (onto B M M) D M M)
    (h : Γ ⊢[PRAAx] mixed A B D M) :
    Γ ⊢[PRAAx] same D (rightMap (onto A M M) (onto B M M) M M M) M M := by
  have t := extend_left A B (rightMap D B M M M) M M M a h
  have r := chain t (chain (flip (assoc (onto A M M) D B M M M M)) (post B M u))
  exact chain (reverse_fixed _ _ _ b d v) (flip (extend_right B _ _ M M M r))

theorem spanning (A P R X M L : PTm n)
    (g : Γ ⊢[PRAAx] contains P A M M)
    (e : Γ ⊢[PRAAx] same (adjoint R L M) (rightMap A X M M L) M L) :
    Γ ⊢[PRAAx] contains P (gram R L M) M M :=
  combinations P (adjoint R L M) R M L M
    (replace_columns _ _ _ _ _ e (combinations P A X M M L g))

theorem intersection_gram (A B R X Y M L : PTm n)
    (a : Γ ⊢[PRAAx] orthogonal (onto A M M) M) (b : Γ ⊢[PRAAx] orthogonal (onto B M M) M)
    (u : Γ ⊢[PRAAx] contains (onto A M M) A M M) (v : Γ ⊢[PRAAx] contains (onto B M M) B M M)
    (o : Γ ⊢[PRAAx] coisometry R L M)
    (x : Γ ⊢[PRAAx] same (adjoint R L M) (rightMap A X M M L) M L)
    (y : Γ ⊢[PRAAx] same (adjoint R L M) (rightMap B Y M M L) M L)
    (h : Γ ⊢[PRAAx] mixed A B (gram R L M) M) :
    Γ ⊢[PRAAx] same (gram R L M) (rightMap (onto A M M) (onto B M M) M M M) M M :=
  intersection _ _ _ _ a b (projection _ _ _ o)
    (spanning _ _ _ _ _ _ u x) (spanning _ _ _ _ _ _ v y) h

#print axioms reverse_fixed
#print axioms intersection
#print axioms spanning
#print axioms intersection_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
