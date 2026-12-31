import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelFormula
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueAnnihilation

/-! # Separation by the prime kernels containing a given generator

Suppose A kills the local column W. Lift W modulo p to an integral
column Z. If its residue is nonzero, choose a nonzero multiple T of Z
with prime annihilator. Then A belongs to that prime, whereas W cannot
belong to it since that would force T squared to vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect integer_regular integral_of_integer)
open RationalIntegralRepresentation (residuePlace subst_residuePlace orderData prime_multiple)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (inRegAlg regRep subst_regRep inRegAlg_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D A W X T r : PTm n}

def vanishes (p E h T X r : PTm n) :=
  bound p (matMul (regRep E h T) X h h r) h r (ZT.ofNat one)

ipra_subst vanishes [subst_bound,subst_matMul,subst_regRep]

def atPrimes (p E h A X r : PTm n) :=
  let s := fun t : PTm n => Syn.shift t
  Fm.all (residuePlace (s E) (s h) (s p) (var 0) ⟶
    vanishes (s p) (s E) (s h) (var 0) (s A) (s h) ⟶
    vanishes (s p) (s E) (s h) (var 0) (s X) (s r))

ipra_subst atPrimes [subst_residuePlace,subst_vanishes]

theorem atPrimes_apply (test : Γ ⊢[PRAAx] atPrimes p E h A X r)
    (w : Γ ⊢[PRAAx] residuePlace E h p T) (sel : Γ ⊢[PRAAx] vanishes p E h T A h) :
    Γ ⊢[PRAAx] vanishes p E h T X r := by
  ipra_elim test at T with [w,sel] using [atPrimes,subst_residuePlace,subst_vanishes]

theorem prime_separation (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (red : Γ ⊢[PRAAx] reducedAt p E h)
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (ia : Γ ⊢[PRAAx] integralRect p A h h)
    (iw : Γ ⊢[PRAAx] integralRect p W h one)
    (aw : Γ ⊢[PRAAx] bound p (matMul A W h h one) h one (ZT.ofNat one))
    (test : Γ ⊢[PRAAx] atPrimes p E h A W one) :
    Γ ⊢[PRAAx] bound p W h one (ZT.ofNat one) := by
  obtain ⟨Z,lift⟩ := integer_lift hp iw
  have bz := border_iff_bound hp ord.andE₂.andE₂.andE₂.andE₂ lift.andE₁
  have cases : Γ ⊢[PRAAx] latticeMem (border p h) h Z ⋎ neg (latticeMem (border p h) h Z) :=
    eq_or_ne _ _
  ipra_cases cases as [zeroZ,nz] with [hp,ord,red,ra,ia,aw,test,lift,bz]
  · exact from_difference hp lift.andE₂ (bz.iffMp zeroZ)
  obtain ⟨U,u⟩ := prime_multiple ord hp lift.andE₁ (.impI (nz.wk.impE (bz.wk.iffMpr .hyp0)))
  have alg := ord.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have az := transfer hp aw (leftAt hp ia lift.andE₂)
  have w := u.andE₂
  have tw := atPrimes_apply test w (annihilate_multiple hp alg base ra u.andE₁ az)
  have it := integral_of_integer hp (integer_regular base w.andE₁)
  have tz := transfer hp tw (leftAt hp it lift.andE₂)
  have sq := annihilate_multiple hp alg base (inRegAlg_regRep _ _ _ _ alg.andE₁) u.andE₁ tz
  have z := reduced_column hp alg base ord.andE₂.andE₂.andE₁ red w.andE₁ sq
  have bt := border_iff_bound hp ord.andE₂.andE₂.andE₂.andE₂ w.andE₁
  exact .botE _ (w.andE₂.andE₁.impE (bt.iffMpr z))

#print axioms subst_atPrimes
#print axioms atPrimes_apply
#print axioms prime_separation

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
