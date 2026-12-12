import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAssembledForm

/-! A trace family on successive ranks. The summand has two
integer coordinates per split place. At level (i+1,x) the
ambient table is multiplied by the square of the prime at
(i,x). To append a summand we undo the scaling of the old
level, whose prime may be different. The default factor one
only matters when a prime input is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadNeighborRankWeights.Program (previous previous_at)
open SpreadNeighborClearing (reciprocal)
open SpreadNeighborReciprocalScale (subst_reciprocal)
open SpreadNeighborDiscriminantMatrix (scale subst_scale)
open SpreadNeighborAssembledForm (append subst_append)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Family where
  places : PTm 1
  split : PTm 1
  discriminant : PTm 1
  reference : PTm 2
  ordinary : PTm 2
  bases : PTm 2

namespace Family

def width (F : Family) (x : PTm n) := two*inst1 F.places x
def size (F : Family) : PTm 1 := F.width (sndT (var 0)) * fstT (var 0)

def price (F : Family) (y : PTm n) :=
  let p := succ (pred (inst1 F.split (inst1 previous y)))
  p*p

def adjust (F : Family) : PTm 1 := reciprocal (F.price (var 0))

def ambient (F : Family) (j t y : PTm n) :=
  scale (signed (F.price y) zero) (inst2 F.ordinary j (pairT t y)) (inst1 F.size y)

def enlarged (F : Family) (j t z y : PTm n) :=
  append (F.ambient j t z) (inst2 F.reference j (sndT y))
    (inst1 F.adjust z) (inst1 F.size z) (inst1 F.size y)

def forms (F : Family) : PTm 2 :=
  let t := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  sel (fstT (var 1)) (F.enlarged (var 0) t (inst1 previous y) y)
    (F.ambient (var 0) t y)

ipra_subst width [subst_inst1]
ipra_subst price [subst_inst1]
ipra_subst ambient [subst_scale,subst_signed,subst_price]
ipra_subst enlarged [subst_append,subst_ambient]

theorem size_at (F : Family) (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 F.size (pairT i x) ≐ F.width x*i := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT i x] F.size ≐ _
  simp only [size,subst_width,subst_sndT,subst_fstT,PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [snd_pair,fst_pair] using [subst_width]

theorem size_step (F : Family) (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 F.size (pairT (succ i) x) ≐ inst1 F.size (pairT i x) + F.width x :=
  (size_at _ _ _).eqTrans ((mul_succ _ _).eqTrans (congrAdd (size_at _ _ _).eqSymm (.eqRefl _)))

theorem price_positive (F : Family) (y : PTm n) : Γ ⊢[PRAAx] le one (F.price y) := by
  unfold price
  dsimp only
  ipra_le!

theorem price_at (F : Family) (i x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 F.split (pairT i x))) :
    let p := inst1 F.split (pairT i x)
    Γ ⊢[PRAAx] F.price (pairT (succ i) x) ≐ p*p := by
  intro p
  unfold price
  dsimp only
  ipra_rw [previous_at] using [subst_inst1]
  have e := (Common.pos_of_two_le hp.andE₁).eqSymm
  exact congrMul e e

theorem adjust_at (F : Family) (z : PTm n) :
    inst1 F.adjust z = reciprocal (F.price z) := by
  simp only [adjust,inst1,subst_reciprocal,subst_price,Syn.subst_var,Matrix.cons_val_zero]

theorem ambient_at (F : Family) (j t y : PTm n) :
    Γ ⊢[PRAAx] inst2 F.forms j (pairT zero (pairT t y)) ≐ F.ambient j t y := by
  refine Prf.eqTrans ?_ (sel_zero (a := F.enlarged j t (inst1 previous y) y) (.eqRefl zero))
  ipra_eval [forms,sel,subst_enlarged,subst_ambient]

theorem split_at (F : Family) (j t i x : PTm n) :
    let y := pairT (succ i) x
    Γ ⊢[PRAAx] inst2 F.forms j (pairT one (pairT t y)) ≐ F.enlarged j t (pairT i x) y := by
  intro y
  refine Prf.eqTrans ?_ (sel_one (d := F.ambient j t y) (.eqRefl one))
  unfold y
  ipra_eval [forms,sel,subst_enlarged,subst_ambient]
  ipra_rw [previous_at] using [subst_enlarged]

#print axioms split_at
#print axioms price_at

end Family
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily
