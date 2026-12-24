import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTagRealization

/-! # Local laws of a pair of tag programs

State the identities on existing witnesses. These laws do not
presuppose that every proposed tag pair occurs. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {b : ClassImage} {a j T S R m H I J L : PTm 1}
  {P Q : PTm 3} {u w : PTm 1}

abbrev Live (b : ClassImage) (M : PRAModel) (x : M.V) (a : PTm 1) :=
  (classBit b.E b.e b.d b.D a ≐ one) ∈ theory M x

def principal (b : ClassImage) :=
  classIndex b.E b.e b.d b.D (RationalMatrixAlgebra.identityMat b.d)

structure TagLaws (b : ClassImage) (M : PRAModel) (x : M.V) (P Q : PTm 3) : Prop where
  unit : ∀ {u}, b.Live M x u → b.Produces M x P Q b.principal u u
  swap : ∀ {a u w}, b.Live M x a → b.Live M x u → b.Live M x w →
    b.Produces M x P Q a u w → b.Produces M x P Q u a w
  replace : ∀ {a u v w}, b.Live M x a → b.Live M x u → b.Live M x v → b.Live M x w →
    (b.label u ≐ b.label v) ∈ theory M x →
    b.Produces M x P Q a u w → b.Produces M x P Q a v w

theorem principal_live (ord : orderData b.E b.e b.d b.D ∈ theory M x) :
    b.Live M x b.principal := by
  ipra_derive [ord]
  have on := active (rows_pos ord)
  have eq : _ ⊢[PRAAx] b.address zero ≐ b.principal :=
    (unit_row ord (Common.one_le_succ _)).andE₂.andE₂
  ipra_rw [eq] at on using [subst_classBit]
  exact on

theorem Produces.unique (f : b.Produces M x P Q a u w)
    (ord : orderData b.E b.e b.d b.D ∈ theory M x) {z : PTm 1}
    (hw : b.Live M x w) (hz : b.Live M x z) (g : b.Produces M x P Q a u z) :
    (b.label w ≐ b.label z) ∈ theory M x := by
  ipra_derive [ord,hw,hz,p := f.1,q := f.2,r := g.1,s := g.2]
  exact (label_iff ord hw hz).iffMpr (.andI (p.eqTrans r.eqSymm) (q.eqTrans s.eqSymm))

#print axioms principal_live
#print axioms Produces.unique

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassImage
