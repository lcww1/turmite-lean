"""Independent literal RRLL replay of Uriel's pair of upper turn sequences."""
wheel="RRLL"
board={}
for lap,word in enumerate(["RLLRLLRLLLRRRL","LL"],1):
    x=y=d=0
    seen=set()
    reads=[]
    for move in range(1,2*len(word)+1):
        c=x,y
        if y>=0:
            z=word[move-1]
            if c not in seen:
                seen.add(c)
                j=x,-1-y
                assert board.get(c,0)==board.get(j,0)
                if board.get(c,0)%2==0:
                    board[c]=board[j]=wheel.index(z)
            assert wheel[board[c]]==z
            reads.append(c)
        t=wheel[board[c]]
        board[c]=(board[c]+1)%4
        d=(d+(1 if t=='R' else -1))%4
        u,v=((0,1),(1,0),(0,-1),(-1,0))[d]
        x,y=x+u,y+v
        assert ((x,y,d)==(0,0,0))==(move==2*len(word))
    assert len(reads)==len(word)
    assert all(board[c]==board[c[0],-1-c[1]] for c in seen)
    print('lap',lap,'moves',move,'upper reads',list(enumerate(reads,1)))
    print('remaining locks',sum(y>=0 and j%2 for (x,y),j in board.items()))
    if lap==1:
        assert reads.index((-1,0))<reads.index((0,0),1)<reads.index((-1,0),reads.index((-1,0))+1)
        assert not (board[-1,0]%2 or board[0,0]%2)
