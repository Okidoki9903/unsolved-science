"""Integer margins for the two regular streams on a word without triple runs."""



def margins(m):
    table_right = 10*m-((2*(2*m-1)+2)//3)
    davies_right = 10*m-2-((2*(2*m-2)+2)//3)
    gaps = [table_right-8*m-2, davies_right-8*m-4]
    for last, first, cap, add, endpoint in (
        (2*m-1, 0, 2*m-1, 3, table_right),
        (2*m, 1, 2*m, 0, davies_right),
    ):
        for i in range(first,m):
            if first == 0 and i == m-1:
                continue
            d = (last-i)//3
            if 2*i+d <= cap:
                gaps.append(endpoint-(8*m+add+i-d))
    return min(gaps)


if __name__ == "__main__":
    print([(m,margins(m)) for m in range(11,25) if m%3])
    if any(margins(m)<=0 for m in range(11,400) if m%3):
        raise ValueError("endpoint bound")
