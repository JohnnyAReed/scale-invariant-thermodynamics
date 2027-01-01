# Scale-Invariant Dissipation Bounds in Lean 4

Formal verification of non-equilibrium dissipation bounds for scale-invariant attractors under active restoration kernels on finite probability simplices.

## Overview
This repository provides a self-contained, machine-checked Lean 4 formalization establishing the thermodynamic lower bound on heat dissipation required to maintain an invariant target prior ($P^*$) against environmental perturbations ($P_{\text{env}}$) in the thermalized ($T &gt; 0$) Landauer regime on finite probability simplices.

### Key Theorems Verified
1. **Pushforward Mass Conservation (`ScaleInvariant.pushforward`):** Rigorous double-summation proof that deterministic coarse-graining maps on finite simplices preserve total probability mass.
2. **First-Principles Gibbs' Inequality (`ScaleInvariant.gibbs_inequality`):** Complete proof that $0 \le D_{\text{KL}}(P \parallel Q)$ derived from the elementary concavity of the natural logarithm without measure-theoretic axioms.
3. **Restoration Dissipation Bound (`ScaleInvariant.active_restoration_dissipation_bound`):** Proof that active restoration satisfying the Landauer lower bound $Q_{\text{diss}} \ge k_B T D_{\text{KL}}(P_{\text{env}} \parallel P^*)$ yields strictly non-negative heat dissipation.

## Building the Project

Ensure you have [elan](https://github.com/leanprover/elan) (the Lean version manager) installed:

```bash
git clone git@github.com:JohnnyAReed/scale-invariant-thermodynamics.git
cd scale-invariant-thermodynamics
lake update
lake build

```

Verified with Lean 4 toolchain `leanprover/lean4:v4.8.0`.
Contains 0 sorries and 0 custom axioms (depends only on standard Lean axioms).
