# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Salazar–Shahbeigi question on passive and classical memory for dephasing superchannels

## Original statement

    For every finite system dimension $d\ge 1$ and memory dimension $r\ge 1$, let $\tau$ be a memory density matrix and let $N_{\mathrm{en}}$ and $N_{\mathrm{de}}$ be channels on the joint system and memory. Suppose this realization implements a dephasing superchannel with Gram matrix $C$, and the memory is passive. Must $C$ be classical, meaning that there exist finitely many weights $q_a\ge 0$ with $\sum_a q_a=1$ and $d\times d$ Gram matrices $P_a,Q_a$ such that $C=\sum_a q_a(P_a\otimes Q_a)$?

## Source or original work

    Roberto Salazar and Fereshte Shahbeigi, “Dephasing Noise Simulation for Coherence-Generating Devices,” arXiv:2403.19247v1 (28 March 2024). Journal version in Phys. Scr. 100 (2025), 085110, DOI 10.1088/1402-4896/adda94. §V.C, “Dephasing superchannels acting on qubit channels,” p. 7 (PDF p. 7), left column, first paragraph after the proof of Proposition 1, asking “whether a passive memory in any dimension is equivalent to a classical memory.”

## Definitions and assumptions

    All matrices are complex, and density matrices are positive semidefinite with trace one. A Gram matrix is positive semidefinite with unit diagonal. The matrix $C$ has rows and columns indexed by pairs (output index, input index). Its diagonal blocks coincide, so $C_{(i,j),(i,l)}=C_{(k,j),(k,l)}$ for all $i,k,j,l$. Each channel is given by a finite Kraus family $(K_a)_a$ with $\sum_a K_a^\dagger K_a=I$. For a system channel $E$, the implementation is
    
    $$\Xi[E](\rho)=\operatorname{Tr}_M\!\left[N_{\mathrm{de}}\!\left((E\otimes\mathrm{id}_M)\!\left(N_{\mathrm{en}}(\rho\otimes\tau)\right)\right)\right].$$
    
    where the trace discards the memory. The implementation must satisfy the entrywise Choi identity for every system channel $E$.
    
    $$J(\Xi[E])=C\odot J(E),\qquad J(E)_{(i,j),(k,l)}=d^{-1}[E(|j\rangle\langle l|)]_{ik}.$$
    
    Passivity requires the following equality for every pair of system density matrices $\rho,\sigma$, where the trace discards the system.
    
    $$\operatorname{Tr}_S N_{\mathrm{en}}(\rho\otimes\tau)=\operatorname{Tr}_S N_{\mathrm{en}}(\sigma\otimes\tau).$$
