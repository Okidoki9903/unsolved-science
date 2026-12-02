"""Score all k logical bits of a CSS memory using packed GF(2) coordinates.

For Z memory measured in the Z basis, pass H_Z as syndrome_checks and H_X
as stabilizers. For X memory exchange them. Physical corrections and raw
terminal measurements use the original qubit indexing and little-endian packbits.
"""
import numpy as np


def _bits(word):
    while word:
        low=word & -word
        yield low.bit_length()-1
        word ^= low


def _as_mask(row):
    if isinstance(row,(int,np.integer)):
        return int(row)
    mask=0
    for q in row:
        mask ^= 1<<int(q)
    return mask


def _mask_rows(rows):
    if hasattr(rows,"tocsr"):
        csr=rows.tocsr(copy=True)
        csr.sum_duplicates()
        return [_as_mask(csr.indices[lo:hi][(csr.data[lo:hi].astype(np.int64)&1)!=0])
                for lo,hi in zip(csr.indptr,csr.indptr[1:])]
    return [_as_mask(row) for row in rows]


def _echelon(rows):
    pivots={}
    for row in rows:
        while row and row.bit_length()-1 in pivots:
            row ^= pivots[row.bit_length()-1]
        if row:
            pivots[row.bit_length()-1]=row
    return pivots


def _contains(word,pivots):
    while word and word.bit_length()-1 in pivots:
        word ^= pivots[word.bit_length()-1]
    return word==0


class BlockReadout:
    def __init__(self,n,syndrome_checks,stabilizers):
        self.n=n
        self._checks=_mask_rows(syndrome_checks)
        rows=_mask_rows(stabilizers)
        if any(r<0 or r>>n for r in self._checks+rows):
            raise ValueError("qubit outside code")
        self._check_pivots=_echelon(self._checks)
        self._stabilizers=_echelon(rows)
        all_qubits=(1<<n)-1
        synd_coordinates=sum(1<<q for q in self._check_pivots)
        complement=all_qubits ^ synd_coordinates
        projected=_echelon(r&complement for r in rows)
        if len(projected)!=len(self._stabilizers):
            raise ValueError("stabilizers lose rank after syndrome-column elimination")
        logical_positions=complement ^ sum(1<<q for q in projected)
        physical_to_logical={q:i for i,q in enumerate(_bits(logical_positions))}
        self.k=len(physical_to_logical)
        labels=[0]*n
        for q in range(n):
            if q in physical_to_logical:
                labels[q]=1<<physical_to_logical[q]
            elif q in projected:
                image=0
                for j in _bits(projected[q] ^ (1<<q)):
                    image ^= labels[j]
                labels[q]=image
        self._labels=labels
        self._tables=None
        self._physical_bytes=(n+7)//8
        self._logical_bytes=(self.k+7)//8

    def logical_mask(self,word):
        """Packed k-bit quotient label, including the chosen convention for open syndromes."""
        if word<0 or word>>self.n:
            raise ValueError("invalid physical mask")
        out=0
        for q in _bits(word):
            out ^= self._labels[q]
        return out

    def in_stabilizer(self,word):
        """True exactly when this physical residual is a product of stabilizers."""
        return _contains(word,self._stabilizers)

    def closed(self,word):
        return all((word&r).bit_count()%2==0 for r in self._check_pivots.values())

    def close(self,word):
        """Match the syndrome by flipping only the chosen pivot qubits."""
        for q,row in sorted(self._check_pivots.items()):
            if (row & word).bit_count()%2:
                word ^= 1<<q
        return word

    def obs_masks(self):
        """Optional complete O matrix as k Python integer rows, in Stim observable order."""
        obs=[0]*self.k
        for q,col in enumerate(self._labels):
            bit=1<<q
            for j in _bits(col):
                obs[j] |= bit
        return obs

    def obs_csr(self):
        from scipy.sparse import csr_matrix
        obs=self.obs_masks()
        indices=[]; indptr=[0]
        for row in obs:
            indices.extend(_bits(row))
            indptr.append(len(indices))
        return csr_matrix((np.ones(len(indices),dtype=np.uint8),indices,indptr),
                          shape=(self.k,self.n))

    def _byte_tables(self):
        if self._tables is None:
            tables=[]
            for b in range(self._physical_bytes):
                table=[0]*256
                for byte in range(1,256):
                    low=byte & -byte
                    q=8*b+low.bit_length()-1
                    table[byte]=table[byte^low]^(self._labels[q] if q<self.n else 0)
                tables.append(table)
            self._tables=tables
        return self._tables

    def packed_logicals(self,physical,*,already_packed=False):
        """Map shots×n raw terminal bits or predicted frames to little-endian packed k-bit rows."""
        physical=np.asarray(physical)
        if physical.ndim!=2:
            raise ValueError("expected a shot-by-physical-qubit or packed-byte array")
        if already_packed:
            if physical.shape[1]!=self._physical_bytes or physical.dtype!=np.uint8:
                raise ValueError("packed data must have ceil(n/8) uint8 columns")
            packed=physical
        else:
            if physical.shape[1]!=self.n:
                raise ValueError("wrong physical width")
            packed=np.packbits(physical,axis=1,bitorder="little")
        out=np.empty((len(packed),self._logical_bytes),dtype=np.uint8)
        tables=self._byte_tables()
        for i,row in enumerate(packed):
            value=0
            for t,byte in zip(tables,row):
                value ^= t[byte]
            out[i]=np.frombuffer(value.to_bytes(self._logical_bytes,"little"),dtype=np.uint8)
        return out

    def block_failures(self,raw_terminal,predicted_frame,*,already_packed=False):
        actual=self.packed_logicals(raw_terminal,already_packed=already_packed)
        prediction=self.packed_logicals(predicted_frame,already_packed=already_packed)
        return np.any(actual!=prediction,axis=1)
