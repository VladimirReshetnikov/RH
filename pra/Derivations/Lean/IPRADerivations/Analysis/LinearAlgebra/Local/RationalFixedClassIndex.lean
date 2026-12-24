import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInvariantImageBound

/-! # Lower bounds on the index from the fixed-class count -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {σ G : PTm 2}
variable {k r a b i j u v : PTm 1}

theorem ClassHom.index_of_fixed (g : ClassHom M x p q k r G) (s : ClassHom M x p p k k σ)
    (inv : ∀ {a}, p.Active M x a → (inst2 G (inst2 σ a (var 0)) (var 0) ≐
      inst2 G a (var 0)) ∈ theory M x)
    {n : PTm 1} (bound : le (n * p.fixedCount σ) q.classNumber ∈ theory M x) :
    le n (orbitQuotient p q G r).card ∈ theory M x := by
  ipra_derive [ord := s.source,bound,c := g.fixed_index_bound s inv]
  have pos := ClassImage.card_pos (b := p.values (p.fixedReader σ)) ord
  exact Common.mul_cancel_le pos (le_congr (mul_comm _ _) (mul_comm _ _) (le_trans bound c))

theorem ClassHom.index_of_ratio (g : ClassHom M x p q k r G) (s : ClassHom M x p p k k σ)
    (inv : ∀ {a}, p.Active M x a → (inst2 G (inst2 σ a (var 0)) (var 0) ≐
      inst2 G a (var 0)) ∈ theory M x)
    {m n h : PTm 1} (pos : le one h ∈ theory M x) (ratio : le (n * h) m ∈ theory M x)
    (bound : le (p.fixedCount σ * m) (h * q.classNumber) ∈ theory M x) :
    le n (orbitQuotient p q G r).card ∈ theory M x := by
  apply g.index_of_fixed s inv
  ipra_derive [pos,ratio,bound]
  apply Common.mul_cancel_le pos
  have f := le_trans (Common.mul_le_mul (le_refl (p.fixedCount σ)) ratio) bound
  exact le_congr (by ipra_ring) (.eqRefl _) f

#print axioms ClassHom.index_of_fixed
#print axioms ClassHom.index_of_ratio

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
