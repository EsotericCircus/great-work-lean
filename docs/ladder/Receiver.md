# Rung three | What a receiver adds

A source distributes a fair bit over two orthogonal photon polarizations of equal energy. Both detector outputs count. In the aligned basis the two possible inputs give distinct outputs. A 45-degree rotation makes each output equally likely for either input. See [MIT quantum optical communication, lecture 16, table 1](https://ocw.mit.edu/courses/6-453-quantum-optical-communication-fall-2016/fe140977568cdb60cb9f3470e59ed8ac_MIT6_453F16_Lect16_Notes.pdf).

[CHOSEN] The two joint probability tables in quarters are

$$P_{\rm aligned}=\tfrac14\begin{pmatrix}2&0\\0&2\end{pmatrix},\qquad P_{\rm diagonal}=\tfrac14\begin{pmatrix}1&1\\1&1\end{pmatrix}.$$

[FORMAL] The [finite model](../../GreatWorkLean/Ladder/InterfaceTest.lean) checks normalization, equal marginal counts, dependence in the aligned case, independence in the diagonal case and all deterministic guessing rules in the diagonal case. A shared input reading cannot even classify independence for these two receivers. The interpretation as one bit versus zero bits of mutual information follows from the standard definition outside Lean. This compares fixed measurements, not optimized channel capacities.

## Transport and capacity

For a localized vacuum electromagnetic field the local energy-flow bound $|\mathbf S|\le cu$ implies $|\int \mathbf S\,d^3x|\le c U=m_{\rm eq}c^3$ by the triangle inequality. See [Kaiser, equation 6](https://arxiv.org/pdf/1105.4834#page=3). The vector integral here and the later signed radial integral are distinct. Equal counterpropagating beams can cancel in the first even if their individual modulations can be read.

[CHOSEN] For a steady one-way vacuum beam of power $P$ in a segment of length $L$ before loss, $U=PL/c$. Hence $P=m_{\rm eq}c^3/L$. For the ideal broadband pure-loss bosonic channel with frequency-independent transmissivity $\eta$, divide the total capacity in [Giovannetti et al., equation 15](https://arxiv.org/pdf/quant-ph/0308012#page=3) by the transmission duration to obtain the bit rate

$$C_{\rm rate}=\frac{1}{\ln 2}\sqrt{\frac{\pi\eta P}{3\hbar}}
=\frac{1}{\ln 2}\sqrt{\frac{\pi\eta m_{\rm eq}c^3}{3\hbar L}}.$$

This change of variables introduces no independent capacity law. At fixed power, increasing the lossless segment length increases its in-flight energy in the same proportion. The predicted rate remains the same. Equating the bare third rung to a stored bit count remains [HYPOTHESIS].
