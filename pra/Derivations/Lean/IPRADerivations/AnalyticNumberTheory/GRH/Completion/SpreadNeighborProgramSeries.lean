import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborProgramStep

/-! From per-rank charts and the square-shell lower counts to the
volume needed by the degree estimate. The split prime can vary
between ranks. The two endpoint masses use the same denominator.

The geometric input has not been constructed here. In particular
the frame list still has to represent a suitable family of integral
lattices, and the weighted lower counts need a density argument. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaHalfPiName (clearing meshAt meshIndex orderAt orderIndex)
open SpreadMassSquareSeries (bounds volume_of_bounds)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (volume lifts)
open SpreadLinkReserve (reserve)
open SpreadBesselFactorials (series)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def costNum (D f W a : PTm n) := top D f W a
def costDen (W a : PTm n) := bottom W a

ipra_subst costNum [top,SpreadLinkRoot.subst_root,FinalLevelPiBracket.denominator,
  FinalLevelPiBracket.piDen,FinalLevelPiBracket.precision,blog,Products.fact,
  clearing,meshAt,meshIndex,orderAt,orderIndex,WallisFinite.Dm,GaussianCoefficientNameBounds.unit]
ipra_subst costDen [bottom,FinalLevelPiBracket.numerator,FinalLevelPiBracket.piNum,
  FinalLevelPiBracket.piDen,FinalLevelPiBracket.precision,blog,Products.fact,BaselQuadrature.Q,
  clearing,meshAt,meshIndex,orderAt,orderIndex,WallisFinite.Dm,GaussianCoefficientNameBounds.unit]

def ready (A : Program) (split : PTm 1) (x D f a i : PTm n) :=
  let p := inst1 split (pairT i x)
  Primes.prime p ⋏ le (succ (num 4*f)) p ⋏ A.charts p i f x ⋏ A.shell p i f x D a

def rows (A : Program) (split : PTm 1) (x D f a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ A.ready split (Syn.shift x) (Syn.shift D)
    (Syn.shift f) (Syn.shift a) (Syn.shift k+var 0))

variable {A : Program} {split : PTm 1} {x D f a k s ρ P Q : PTm n}

theorem steps (W : PTm n) (h : Γ ⊢[PRAAx] A.frames x)
    (hk : Γ ⊢[PRAAx] le one k) (ht : Γ ⊢[PRAAx] lt (k+s) (inst1 A.height x))
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one D)
    (c : Γ ⊢[PRAAx] A.rows split x D f a k s) :
    Γ ⊢[PRAAx] bounds A.total x (costNum D f W a) (costDen W a) k f s := by
  ipra_enter [hi] with [h,hk,ht,hf,hd] using [subst_frames,subst_costNum,subst_costDen,subst_inst1,
    SpreadMassSquareSeries.subst_localStep]
  ipra_obtain ⟨hp,room,g,r⟩ := c.allOpen.wk.impE hi
  exact estimate _ h (by ipra_le! with [hk]) (by ipra_le sl ht + sl hi) hp room hf hd g r

theorem measured (W : PTm n) (h : Γ ⊢[PRAAx] A.frames x)
    (hk : Γ ⊢[PRAAx] le one k) (ht : Γ ⊢[PRAAx] lt (k+(two*ρ+one)) (inst1 A.height x))
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one D)
    (clock : Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ)))
    (c : Γ ⊢[PRAAx] A.rows split x D f a k (two*ρ+one)) :
    Γ ⊢[PRAAx] volume P Q k f ρ (inst2 A.total k x*reserve f (lifts ρ))
      (inst2 A.total (k+(two*ρ+one)) x) (series k (pred (lifts ρ))) :=
  volume_of_bounds _ _ _ _ _ _ _ _ _ hf clock (steps W h hk ht hf hd c)

#print axioms measured

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
