import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderData
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerMinimum

/-! # Choosing the order at the minimizing ideal

The construction takes only the original order data. Neither the
modulus to be tested nor the sieve cutoff enters the search. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

structure OrderProgram where
  E : PTm 1
  e : PTm 1
  d : PTm 1
  D : PTm 1

namespace OrderProgram

variable (p : OrderProgram)

def ideal := classBasis p.d p.D (stabilizerIndex p.E p.e p.d p.D)
def denom := classDenominator p.d p.D
def basis := stage p.E p.ideal p.d p.denom p.d

def enlarged : OrderProgram :=
  let F := overTable p.E p.basis p.d p.denom
  ⟨F,overUnit p.basis p.e p.d p.denom,p.d,basisBound F p.d⟩

end OrderProgram

variable {Γ : List (Fm PTm 1)} {p : OrderProgram} {B T X m : PTm 1}

theorem OrderProgram.chosen (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D) :
    Γ ⊢[PRAAx] fullIdeal p.E p.ideal p.d ⋏ le one p.denom ⋏
      latticeMem p.ideal p.d (scaleMat (natCode p.denom) p.e p.d one) := by
  have hit := stabilizer_minimum ord
  exact ipra_and [(class_entry ord hit).andE₂.andE₁,classDenominator_pos _ _,class_denominator ord hit]

theorem OrderProgram.enlarged_data (ord : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D) :
    Γ ⊢[PRAAx] orderData p.enlarged.E p.enlarged.e p.d p.enlarged.D := by
  ipra_rcases OrderProgram.chosen (p := p) ord as ⟨a,hc,unit⟩
  exact stabilizer_order ord a hc unit

#print axioms OrderProgram.chosen
#print axioms OrderProgram.enlarged_data

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
