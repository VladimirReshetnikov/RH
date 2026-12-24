import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeAddressBit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRetainedCoverage

/-! # Decoding candidates for the prime kernel list

The first component of the address is a possible prime. The
second supplies a column of residues at that modulus. Addresses
outside the residue box need no special treatment. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (readRect readRect_integer subst_readRect)

def rawRows (b : ClassTable) : ClassTable :=
  { b with
    m := fstT (var 0)
    T := readRect (fstT (var 0)) (inst1 b.d (var 1)) one (sndT (var 0))
    S := zero }

def rawFlag (b : ClassTable) : PTm 2 :=
  primeAddressBit (inst1 b.E (var 1)) (inst1 b.d (var 1)) (inst1 b.v (var 1)) b.rawRows.m b.rawRows.T

def rawCount (b : ClassTable) := succ (pairT b.v (pw (pw b.v one) b.d))

theorem raw_modulus (b : ClassTable) (i : PTm 1) : b.rawRows.modulus i = fstT i := by
  simp only [modulus,rawRows,inst2,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]

theorem raw_left (b : ClassTable) (i : PTm 1) :
    b.rawRows.left i = readRect (fstT i) b.d one (sndT i) := by
  simp only [left,rawRows,inst2,subst_readRect,subst_fstT,subst_sndT,subst_inst1,
    one,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {b : ClassTable} {M : PRAModel} {x : M.V}

theorem raw_integral (b : ClassTable) (i : PTm 1) :
    integerRect (b.rawRows.left i) b.d one ∈ theory M x := by
  rw [raw_left]
  ipra_derive []
  exact readRect_integer _ _ _ _

theorem raw_active (ord : orderData b.E b.e b.d b.D ∈ theory M x) (i : PTm 1) :
    active M x b.rawFlag i ↔ prime (b.rawRows.modulus i) ∈ theory M x ∧
      le (b.rawRows.modulus i) b.v ∈ theory M x ∧
      PrimeKernel M x b.E b.d (b.rawRows.modulus i) (b.rawRows.left i) := by
  simp only [active,inst2,rawFlag,subst_primeAddressBit,subst_inst1,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]
  exact primeAddressBit_iff (p := b.rawRows.modulus i) (v := b.v) ord (raw_integral b i)

theorem raw_candidates (ord : orderData b.E b.e b.d b.D ∈ theory M x) :
    b.rawRows.Candidates M x b.rawFlag b.rawCount :=
  ⟨ord,fun i _ a => ((raw_active ord i).mp a).1,fun i _ a => ((raw_active ord i).mp a).2.1,
    fun i _ a => ((raw_active ord i).mp a).2.2⟩

#print axioms raw_modulus
#print axioms raw_left
#print axioms raw_integral
#print axioms raw_active
#print axioms raw_candidates

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
