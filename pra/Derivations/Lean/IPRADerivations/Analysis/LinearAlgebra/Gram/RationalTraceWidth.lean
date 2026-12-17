import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramOrder

/-! # Split ambient columns within the level rank allowance

The requested first width is truncated to the available dimension and
the rank allowance. The second block takes all remaining columns. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalIntegralProjection (rank rank_le)
open RationalMatrixAlgebra (matMul_id_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TraceLift

def firstWidth (m d r : PTm n) := monus d (monus d (monus r (monus r m)))

ipra_subst firstWidth []

def limit (l : TraceLift n) (d r : PTm n) :=
  let m := firstWidth l.m d r
  {l with m := m, k := monus d m}

def fits (l : TraceLift n) (d r : PTm n) := l.m+l.k ≐ d ⋏ le l.m r

theorem limit_fits (l : TraceLift n) (d r : PTm n) :
    Γ ⊢[PRAAx] (l.limit d r).fits d r := by
  let a := monus r (monus r l.m)
  have h : Γ ⊢[PRAAx] le (firstWidth l.m d r) a :=
    Order.monus_le_of_le_add
      (le_congr (.eqRefl _) (add_comm a (monus d a)) (Common.le_add_monus d a))
  exact .andI (eq_add_of_le (Common.monus_le_self d (monus d a))).eqSymm
    (le_trans h (Common.monus_le_self _ _))

theorem limit_preserves {l : TraceLift n} {d r : PTm n} (ok : Γ ⊢[PRAAx] l.fits d r) :
    Γ ⊢[PRAAx] (l.limit d r).m ≐ l.m ⋏ (l.limit d r).k ≐ l.k := by
  have bound := le_of_eq_add ok.andE₁.eqSymm
  have eq : Γ ⊢[PRAAx] firstWidth l.m d r ≐ l.m :=
    (congrMonus (.eqRefl d) (congrMonus (.eqRefl d) (Common.monus_monus_of_le ok.andE₂))).eqTrans
      (Common.monus_monus_of_le bound)
  exact .andI eq ((congrMonus (.eqRefl d) eq).eqTrans (Common.monus_of_eq ok.andE₁.eqSymm))

theorem column_bound (l : TraceLift n) (b : PTm n) {r : PTm n} (ok : Γ ⊢[PRAAx] le l.m r) :
    Γ ⊢[PRAAx] le (rank (vcatMat l.A l.C l.a b l.m) (l.a+b) l.m) r :=
  le_trans (rank_le (matMul_id_right _ _ _)) ok

end TraceLift

namespace TraceDiagram

open MomentParameters (shared)

def limited (d : TraceDiagram 2) (c : Cut 2) (K u : PTm 2) :=
  let x := d.inputs c K
  let a := u*(two*x.f)
  {d with
    left := d.left.limit a (two*x.left.rank*x.f)
    right := d.right.limit a (two*x.right.rank*x.f)}

def fits (d : TraceDiagram n) (r : PairRow n) (u : PTm n) :=
  let a := u*(two*r.f)
  d.left.fits a (two*r.x.cut.rank*r.f) ⋏ d.right.fits a (two*r.y.cut.rank*r.f)

theorem read_limits (d t : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K m : PTm 2) (w u : PTm n) :
    let p := ((d.limited c K m).prepared c K).read w u
    let r := (t.output mix c K).read w u
    Γ ⊢[PRAAx] p.fits r (inst2 m w u) := by
  intro p r
  let a := inst2 m w u*(two*r.f)
  let l := (d.read w u).left
  let k := (d.read w u).right
  have left := l.limit_fits (Γ := Γ) a (two*r.x.cut.rank*r.f)
  have right := k.limit_fits (Γ := Γ) a (two*r.y.cut.rank*r.f)
  dsimp only [fits,TraceLift.fits,p,read,prepared,withScale,storedOrder,crossWeights,limited,
    TraceLift.read,TraceLift.limit]
  simp only [inst2,TraceLift.subst_firstWidth,PTm.subst_monus,PTm.subst_mul,two,one,
    PTm.subst_succ,PTm.subst_zero]
  exact .andI left right

#print axioms read_limits
#print axioms TraceLift.limit_preserves
#print axioms TraceLift.column_bound

end TraceDiagram

end LeanProofs.IPRA.Analysis.PairedDiscriminants
