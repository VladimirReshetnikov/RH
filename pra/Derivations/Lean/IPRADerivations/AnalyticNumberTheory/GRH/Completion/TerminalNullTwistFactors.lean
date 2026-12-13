import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistInverse

/-! Powers and finite products of factors with nonzero reductions
again have nonzero reduction. Thus multiplicities can be applied
without increasing the degree of the monic quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_product_nonzero (p F S H X Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hx : Γ ⊢[PRAAx] neg (packResidueVector p F X ≐ zero))
    (hy : Γ ⊢[PRAAx] neg (packResidueVector p F Y ≐ zero)) :
    Γ ⊢[PRAAx] neg (packResidueVector p F (liftMul p F S H X Y) ≐ zero) := by
  have valid := WordField.first_valid hp hF
  have pos := WordField.pos valid
  have closed := WordField.closed valid (.andI (pack_residue_vector_lt _ _ _ pos) hx)
    (.andI (pack_residue_vector_lt _ _ _ pos) hy)
  exact .impI (closed.andE₂.wk.impE ((pack_product_lift p F S H X Y hp hF).eqSymm.wk.eqTrans Prf.hyp0))

theorem twist_power_nonzero (p F S H X k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hx : Γ ⊢[PRAAx] neg (packResidueVector p F X ≐ zero)) :
    Γ ⊢[PRAAx] neg (packResidueVector p F (liftPower p F S H X k) ≐ zero) := by
  have valid := WordField.first_valid hp hF
  have member := WordField.power_mem valid
    (.andI (pack_residue_vector_lt _ _ _ (WordField.pos valid)) hx) k
  exact .impI (member.andE₂.wk.impE ((lift_power_read p F S H X k hp hF).eqSymm.wk.eqTrans Prf.hyp0))

def twistFactors (f : PTm 2) (p F N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    neg (packResidueVector (Syn.shift p) (Syn.shift F) (inst2 f (var 0) (Syn.shift x)) ≐ zero))
ipra_subst twistFactors [Syn.subst_shift,Syn.shift_subst,subst_packResidueVector]

theorem twist_factor_at (f : PTm 2) (p F N x i : PTm n)
    (h : Γ ⊢[PRAAx] twistFactors f p F N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] neg (packResidueVector p F (inst2 f i x) ≐ zero) := by
  ipra_elim h at i with [hi] using [twistFactors,subst_packResidueVector,subst_inst2]

theorem twist_fold_nonzero (f : PTm 2) (p F S H N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] twistFactors f p F N x) :
    Γ ⊢[PRAAx] neg (packResidueVector p F (liftedProduct f p F S H N x) ≐ zero) := by
  ipra_induct_upto N using [subst_liftedProduct,subst_packResidueVector]
  · have nz := (WordField.identity (WordField.first_valid hp hF)).andE₂
    exact .impI (nz.wk.impE ((packed_fold_zero f p F S H x hp hF).eqSymm.wk.eqTrans Prf.hyp0))
  · ipra_step [ih,hi] with [hp,hF,h] using [Fermat.subst_prime,subst_twistFactors,
      subst_liftedProduct,subst_packResidueVector]
    ipra_scope i sh Δ shifting [p,F,S,H,N,x]
    have nz := twist_product_nonzero p' F' S' H' _ _ hp hF ih
      (twist_factor_at f p' F' N' x' i h hi)
    unfold liftedProduct
    ipra_rw [HeckeColengthResidueAlgebra.product_fold_succ] using [subst_packResidueVector]
    exact nz

#print axioms twist_product_nonzero
#print axioms twist_power_nonzero
#print axioms twist_factor_at
#print axioms twist_fold_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
